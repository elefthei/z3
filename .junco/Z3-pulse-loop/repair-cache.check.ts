import assert from 'node:assert/strict';
import { appendFileSync, constants, copyFileSync, cpSync, lstatSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { digest } from './publication.ts';
import { seedHistoricalCache } from './repair-cache.ts';
import { evidenceBytes } from './state.ts';

// Both negative cases leave all genuine evidence and reservations read-only.
export function checkCacheRejections(oldResult:string,beforeOut:string,fixture:string) {
  const tmp = mkdtempSync(join(fixture,'cache-rejections-')), dest = join(fixture,'rejected-seed-'+tmp.split('-').at(-1));
  const changed = ['fstar/Z3TypedRootTests.fst'];
  try {
    const id = JSON.parse(evidenceBytes(join(beforeOut,'evaluator.json')).toString());
    const build = JSON.parse(evidenceBytes(join(beforeOut,'build.json')).toString());
    id.fstarSha256 = '0'.repeat(64); build.evaluator = digest(JSON.stringify(id));
    for (const [file,value] of [['evaluator.json',id],['build.json',build]]) writeFileSync(join(tmp,file),JSON.stringify(value),{flag:'wx',mode:0o600});
    assert.throws(()=>seedHistoricalCache(oldResult,tmp,dest,changed), /Current toolchain, source or evaluator inputs differ/);
    assert.equal(lstatSync(dest,{throwIfNoEntry:false}),undefined);

    for (const f of ['build.json','evaluator.json']) copyFileSync(join(beforeOut,f),join(tmp,f));
    cpSync(join(beforeOut,'source'),join(tmp,'source'),{recursive:true,mode:constants.COPYFILE_FICLONE});
    appendFileSync(join(tmp,'source',changed[0]),'\n');
    assert.throws(()=>seedHistoricalCache(oldResult,tmp,dest,changed), /Retained native source changed: fstar\/Z3TypedRootTests\.fst/);
    assert.equal(lstatSync(dest,{throwIfNoEntry:false}),undefined);
  } finally { rmSync(tmp,{recursive:true}); }
}
