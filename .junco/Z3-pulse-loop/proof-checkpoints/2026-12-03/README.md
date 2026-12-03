# Proof checkpoint · 2026-12-03 07:06 UTC

`proofs.tar.xz` contains the complete Z3 `get-proof` output for **741 retained public-input UNSAT queries**, stored as 736 distinct terms. This is the proof data, not a pointer to a running service. `queries.jsonl` maps each input path, input SHA-256, check index and UNSAT callback ordinal to its term. Repeated terms share one archive member.

| Retained source | Round | Query proofs | Native finite-field replays |
|---|---:|---:|---:|
| Finite-field example saved beyond the retention window | 0 | 1 | 1 |
| Fixed proof regressions | 149 | 16 | 0 |
| Generated finite-field cases | 150 | 19 | 19 |
| Sampled SMT-LIB | 151 | 187 | 0 |
| Extended SMT-LIB sample | 152 | 224 | 0 |
| Fixed QF_BV suite | 153 | 294 | 0 |

For every query, a separate process running the **same Z3 implementation** also returned `unsat`. For 20 queries the factory additionally recorded a successful `ff-check-native-proof` response. The other 721 terms have no replay claim. These numbers are not Pulse checker ACCEPT results, unique theorems, or a proof that Z3 is correct.

`checkpoint.json` records the source revisions, sampling seeds, solver identity, per-round outcomes and checksums. The public input selections were regenerated from those pins and compared by input digest. Input files are not bundled. At capture, 655 other retained query proofs came from private benchmark inputs; their contents, identifiers and individual hashes are not included. Older rounds that the factory had already rotated out or deleted on restart are not recoverable from this checkpoint.

## Verify and read a proof

From this directory, with Python 3.11+ and the workflow sources in the same checkout:

```sh
python3 -IB ../verify.py .
# Stream one full term to stdout, without unpacking the rest to disk.
hash=$(jq -r 'select(.round == 0) | .sha256' queries.jsonl)
tar -xOJf proofs.tar.xz "objects/$hash.smt2"
```

The verifier checks every indexed object's actual bytes, size and proof-term structure and rejects missing, additional or duplicate archive members. It does not re-prove the source theorems.

## F* proof-author work

`candidate.patch` is the complete authored edit to `fstar/Z3BvExtract.fst`, for `Z3BvExtract.lemma_concat_across`. It is stored as a patch rather than applied to the production checker: the captured factory state had no completed verifier result or accepted source commit for it. Inspect it with `git apply --stat candidate.patch`. The patch applies to `Z3Prover/z3` master at `c1b7dc0e` (`fstar/Z3BvExtract.fst`, blob `1175b61e`). That module does not exist on `feat/fstar-independent-proof-checker`, so the patch is a historical record here and cannot be applied to this branch.

After capture, the exact patch was applied to an isolated copy of master `c1b7dc0e`'s `fstar/` tree. The pinned F* compiler checked the 22-module dependency closure from an empty cache with warnings as errors, using the checkout-built Z3 solver. It reported `Verified module: Z3BvExtract` and `All verification conditions discharged successfully`. This was a standalone module check, not a full native checker build or a 242-case promotion.
