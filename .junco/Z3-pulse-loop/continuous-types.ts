import type { withCollectionRunner } from './collection-runner.ts';
import type { Paths } from './state.ts';
import type { Parent } from './publication.ts';
import type { ProofTask } from './target.ts';
import type { RecoveryWorkspace } from './recovery-tools.ts';

export type CampaignRuntime = {
  paths:Paths; parent:Parent; signal:AbortSignal;
  collection:Parameters<typeof withCollectionRunner>[0]; recorder:Parameters<typeof withCollectionRunner>[1]; trace?:Parameters<typeof withCollectionRunner>[4];
  promote(workspace:string,tree:string,patch:string):Promise<void>;
};
export type Assessment = {task?:ProofTask; outcome:'retry'|'verified'|'rejected'|'exhausted'|'deferred'; reason:string};
export type ProofRound = { assess(settlement:unknown):Promise<Assessment>; grant():RecoveryWorkspace|undefined; close():void };
