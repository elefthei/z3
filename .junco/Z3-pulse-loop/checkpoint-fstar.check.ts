import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { mkdir, mkdtemp, readFile, readdir, realpath, rm, writeFile } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import { tools, type tracer } from 'junco';
import { FstarCheckpointTimeout, timeoutExe, withCheckpointCompiler } from './checkpoint-fstar.ts';
import { withCollectionRunner } from './collection-runner.ts';
import { sh, type Run } from './evaluation.ts';
import { fixtureToolchain } from './recovery-verify.check.ts';

const probe = `#!/usr/bin/python3
import json, os, signal, sys, time
args = sys.argv[1:]
if args[0] == 'tree':
    print('tree ready', flush=True)
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    child = os.fork()
    if child:
        with open(args[1]+'.tmp', 'w') as f: json.dump([os.getpid(), child], f)
        os.rename(args[1]+'.tmp', args[1])
        if args[2] == 'orphan': sys.exit(9)
    time.sleep(25)
elif args[0] == 'exit': sys.exit(int(args[1]))
else:
    with open('/proc/%d/cmdline'%os.getppid(),'rb') as f: parent = f.read().decode().split('\\0')[:-1]
    print(json.dumps([os.getcwd(), args, parent]))
`;

async function realCompiler(root: string) {
  const {exe,z3,version} = await fixtureToolchain();
  const cache = join(root, 'checked modules'); await mkdir(cache);
  const flags = ['--timing','--message_format','human','--warn_error','@1..999','--cache_checked_modules','--cache_dir',cache,'--include',cache,'--smt',z3,'--z3version',version];
  await writeFile(join(root, 'Z3Checkpoint.fst'), 'module Z3Checkpoint\nprivate let helper_step (x:nat) : Lemma (x >= 0) = ()\nlet step (x:nat) : Lemma (x >= 0) = helper_step x\n');
  await writeFile(join(root, 'Z3Impossible.fst'), 'module Z3Impossible\nlet impossible () : Lemma False = ()\n');
  await withCheckpointCompiler(exe, root, undefined, async (launcher, signal) => {
    const options = { cwd: root, signal };
    const pass = await sh([launcher, ...flags, 'Z3Checkpoint.fst'], options);
    assert.equal(pass.code, 0, pass.stdout + pass.stderr);
    await readFile(join(cache,'Z3Checkpoint.fst.checked'));
    const fail = await sh([launcher, ...flags, 'Z3Impossible.fst'], options);
    assert.notEqual(fail.code, 0); assert.match(fail.stdout + fail.stderr, /Z3Impossible\.fst/);
    assert.match(fail.stdout + fail.stderr, /Error/);
    console.log('Checked F* command:', JSON.stringify([timeoutExe,'--foreground','--signal=KILL','--','120m',exe,...flags,'Z3Checkpoint.fst']));
  });
}

async function argumentsAndDeadline(root: string, exe: string) {
  await withCheckpointCompiler(exe, root, undefined, async (launcher, signal) => {
    const call = (...args: string[]) => sh([launcher,...args], { cwd: root, signal });
    const version = await call('--version'); assert.equal(version.code, 0, version.stderr);
    const [cwd, argv, parent] = JSON.parse(version.stdout);
    assert.equal(cwd,root); assert.deepEqual(argv,['--version']); assert.notEqual(parent[0],timeoutExe);
    assert.equal(existsSync(join(dirname(launcher),'deadline')),false);
    const args = ['--warn_error','@1..999','--smt',"/checkout's solver/bin/z3",'exact path/Z3Test.fst'];
    for (const first of [true, false]) {
      const r = await call(...args); assert.equal(r.code, 0, r.stderr);
      const [cwd, actual, parent] = JSON.parse(r.stdout) as [string,string[],string[]];
      assert.equal(cwd, root); assert.deepEqual(actual, args);
      const duration = parent[4]!;
      assert.deepEqual(parent,[timeoutExe,'--foreground','--signal=KILL','--',duration,exe,...args]);
      if (first) { assert.equal(duration, '120m'); await Bun.sleep(350); }
      else { assert.match(duration,/^\d+\.\d{9}s$/); assert.ok(parseFloat(duration)>0 && parseFloat(duration)<7199.7); }
    }
    for (const code of [1,137]) assert.equal((await call('exit',String(code))).code, code);
  });
  for (const [deadline,error] of [['1',FstarCheckpointTimeout], ['not a deadline',/driver failed/]] as const) {
    await assert.rejects(withCheckpointCompiler(exe, root, undefined, async (launcher, signal) => {
      await writeFile(join(dirname(launcher),'deadline'), deadline, {flag:'wx'});
      return sh([launcher,'tree',join(root,'never-created'),'orphan'],{cwd:root,signal});
    }), error);
    assert.equal(existsSync(join(root,'never-created')),false);
  }
  await assert.rejects(withCheckpointCompiler(join(root,'missing-executable'), root, undefined,
    (launcher,signal) => sh([launcher,'unused'],{cwd:root,signal})),/driver failed/);
}

async function stopped(pid: number) {
  try { const text = await readFile(`/proc/${pid}/stat`, 'utf8'); return /^[ZX] /.test(text.slice(text.lastIndexOf(')')+2)); }
  catch (error) { if ((error as NodeJS.ErrnoException).code === 'ENOENT') return true; throw error; }
}

async function processTree(root: string, exe: string, run: Run, mode: 'expiry'|'cancel'|'orphan', seed: string, trace: tracer.DataflowProcessEvent[], native: boolean) {
  const out = await mkdtemp(join(root, mode+'-')), pids = join(out,'pids'), log = join(out,'build.log');
  const controller = new AbortController(), operator = Error('operator cancelled');
  const abort = mode === 'cancel' ? setInterval(() => { if (existsSync(pids)) controller.abort(operator); }, 10) : undefined;
  const guard = setTimeout(() => controller.abort(Error('fixture did not drain the compiler process tree')),15_000);
  let passed = false;
  let label: string | undefined;
  try {
    const work = withCheckpointCompiler(exe, out, controller.signal, async (launcher, signal) => {
      if (mode === 'expiry') await writeFile(join(dirname(launcher),'deadline'),
        execFileSync('/usr/bin/python3',['-c','import time; print(time.monotonic_ns()+3_000_000_000,end="")']),{flag:'wx'});
      const cmd = [launcher,'tree',pids,mode]; label = cmd.join(' ');
      const r = await run(cmd,{cwd:out,signal,log});
      if (r.code === 0) passed = true;
      return r.code;
    });
    if (mode === 'orphan') assert.equal(await work,9);
    else if (mode === 'expiry') await assert.rejects(work,e => e instanceof FstarCheckpointTimeout && e.message === 'F* checkpoint timed out after 120 minutes');
    else await assert.rejects(work,e => e === operator);
    assert.equal(passed,false);
    const processes: number[] = JSON.parse(await readFile(pids,'utf8')); assert.equal(processes.length,2);
    for (const pid of processes) assert.ok(await stopped(pid),`fixture process still running: ${pid}`);
    assert.deepEqual((await readdir(out)).sort(),['build.log','pids']);
    // Without a collection the plain runner still reports start and end, but has no seed or snapshot.
    if (!native) {
      const [start,end] = trace;
      assert.ok(trace.length === 2 && start?.phase === 'start' && start.label === label && start.seed === '' && start.stagedDir === undefined && end?.phase === 'end');
      if (mode === 'orphan') { assert.equal(end.outcome,'exit'); assert.equal(end.exitCode,9); }
    } else {
      const end = trace.at(-1);
      assert.ok(end?.phase === 'end');
      if (mode === 'orphan') {
        const start = trace[0];
        assert.ok(start?.phase === 'start');
        assert.equal(start.label,label);
        assert.equal(start.seed,await realpath(seed));
        assert.ok(start.stagedDir?.startsWith(join(dirname(seed),'.marsh',basename(seed),'snap/')));
        assert.ok(trace.some(e => e.phase === 'output' && e.text.includes('tree ready')));
        assert.equal(end.outcome,'exit'); assert.equal(end.exitCode,9);
      } else assert.equal(end.outcome,'cancelled');
    }
  } catch (error) {
    throw Error(`${mode} (${native ? 'native' : 'sh'}): ${await readFile(log,'utf8').catch(() => 'no build log')}`, {cause:error});
  } finally { clearInterval(abort); clearTimeout(guard); }
}

export async function checkCheckpointCompiler() {
  const root = await mkdtemp(join(process.env.PULSE_CHECK_TMPDIR ?? '/btrfs', "Fstar checkpoint's test-"));
  try {
    const exe = join(root,"fixture's compiler"); await writeFile(exe,probe,{mode:0o700});
    await realCompiler(root);
    await argumentsAndDeadline(root,exe).catch(error => { throw Error('compiler argv/deadline fixture', {cause:error}); });
    const seed = join(root,'seed'); execFileSync('/usr/bin/btrfs',['subvolume','create',seed]);
    try {
      const collection = await tools.ToolCollection.create(seed);
      try {
        for (const owner of [undefined,collection]) {
          await withCollectionRunner(owner,undefined,seed,async run => {
            const log = join(root,owner ? 'measured.log' : 'direct.log');
            let feedback = '';
            const result = await run(['/bin/sh','-c','printf progress; printf diagnostic >&2; exit 7'],
              {cwd:seed,log,onStderr:text=>{feedback+=text;}});
            assert.equal(result.code,7);
            assert.equal(feedback,'diagnostic');
            const evidence = await readFile(log,'utf8');
            assert.ok(evidence.includes('progress') && evidence.includes(feedback));
          });
          for (const mode of ['expiry','cancel','orphan'] as const) {
            const trace: tracer.DataflowProcessEvent[] = [];
            await withCollectionRunner(owner,undefined,seed,run => processTree(root,exe,run,mode,seed,trace,owner !== undefined),e => trace.push(e));
          }
        }
      } finally { await collection.close(); }
    } finally { execFileSync('/usr/bin/btrfs',['subvolume','delete',seed]); }
  } finally { await rm(root,{recursive:true}); }
}
