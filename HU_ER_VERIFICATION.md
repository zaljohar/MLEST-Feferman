# Verification of the large Erdős–Rado construction

Date: 7 December 2026.

## Verified result

The integrated build of `MLEST.HUInfinity.ERFinal` completed successfully. The final two canonical theorem types are:

```lean
MLEST.HUInfinity.hu_two_level_from_ER
  (H : MLEST.HUInfinity.ER.ERPartitionTheorem) :
  MLEST.HUInfinity.HUTwoLevelExists

MLEST.HUInfinity.hu_feferman_from_ER
  (H : MLEST.HUInfinity.ER.ERPartitionTheorem) :
  MLEST.HUInfinity.HUFefermanModelExists
```

The sole explicit hypothesis is the partition statement. The large ground array, exact mixed tables, all ground theory laws, both arithmetic interfaces, and HU's graph-coded NNO are constructed in the proofs.

This is a checked conditional endpoint. It is not presented as a premise-free Lean proof: `ERPartitionTheorem` has not been formally proved here. It is also not a separate categorical ETCS certificate or a formal syntactic consistency theorem for NF. See `HU_ER_CONSTRUCTION_CHECKED.md` for the precise mathematical interpretation and scope.

## Toolchain and dependency pin

| Item | Value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0` |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib revision | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Mathlib requested release | `v4.36.0` |
| Dependency manifest | Supplied `lake-manifest.json`, unchanged from the checkpoint |

The source archives omit the downloaded toolchain, dependency repositories, and build cache. Keep the supplied toolchain file and manifest when reproducing the build.

## Integrated build

Command:

```bash
lake build MLEST.HUInfinity.ERFinal
```

Exit status: **0**.

Final log line:

```text
Build completed successfully (6961 jobs).
```

The job count includes dependency/build-system work; it is not a count of newly proved theorems. The build has nonfatal style and deprecation warnings. No proof errors or unfinished-proof warnings occur in the successful endpoint build.

Raw log: `verification-hu-er/ERFinalLakeBuild.log`.

## Final axiom audit

Command:

```bash
lake env lean --trust=0 AuditERFinal.lean
```

Exit status: **0**.

The audit prints the exact endpoint types, the definition of the explicit partition proposition, and the dependencies of eleven principal declarations:

| Audited declaration | Axiom dependencies |
|---|---|
| `exists_rank_array` | Standard three below |
| `LargeArrayData.readoutLaws` | Standard three below |
| `LargeArrayData.theoryLaws` | Standard three below |
| `LargeArrayData.arithmeticLaws_of_names` | Standard three below |
| `ER.CountableDiagram.frame_hasCompositionTable` | Standard three below |
| `ER.CountableDiagram.frame_hasHUNNO` | Standard three below |
| `ER.CountableDiagram.frame_twoLevelTheory` | Standard three below |
| `hu_two_level_of_singleER` | Standard three below |
| `hu_feferman_of_singleER` | Standard three below |
| `hu_two_level_from_ER` | Standard three below |
| `hu_feferman_from_ER` | Standard three below |

The dependencies are exactly:

```text
propext, Classical.choice, Quot.sound
```

There is no `sorryAx`, project-specific axiom, or custom model-existence axiom in these audited proof dependencies. The newly written HU source modules also contain no `sorry`, `admit`, `axiom` declaration, or `unsafe` declaration.

**Axiom inspection is not hypothesis discharge.** The explicit argument `H : ERPartitionTheorem` remains in the final theorem types even though it is not listed as an axiom dependency.

Raw final log: `verification-hu-er/ERFinalAxioms.log`.

An independent audit imported the final module and checked its statements, construction dependencies, same-frame assembly, and the absence of circular table reservation. Its report and raw log are included as `verification-hu-er/ER_LARGE_CONSTRUCTION_AUDIT.md` and `verification-hu-er/er_integrity_audit.log`.

## Original-source integrity

The exact input archive was:

```text
MLEST_HU_ETCS_ER_Shift_Checkpoint_UNVERIFIED.zip
SHA-256:
56aad81a41c005a7223f503a2293f24bdc9b3e3c2fdb51cf35fbf1e4cd571508
```

A byte-for-byte comparison found:

- **325 pre-existing Lean files outside `MLEST/HUInfinity/` unchanged.**
- **No original file missing.**
- **32 new HU proof modules**, containing 5,471 lines at packaging time.
- **Seven existing HU modules repaired** so that the formerly unverified material compiles.

The repaired existing modules are:

```text
MLEST/HUInfinity/IndiscernibleShift.lean
MLEST/HUInfinity/NNO.lean
MLEST/HUInfinity/Operations.lean
MLEST/HUInfinity/ERFilter.lean
MLEST/HUInfinity/ERHull.lean
MLEST/HUInfinity/ERCountable.lean
MLEST/HUInfinity/ERCollection.lean
```

The repairs address elaboration, finite-support/tuple reasoning, simplifier limits, and explicit retention of the intended ground-law parameter in two ERCollection declarations. In particular, the ground-law parameter is genuinely present and supplied in the final construction. No original target predicate was weakened, and no frozen non-HU definition was changed.

The machine-readable comparison is `verification-hu-er/source_delta.json`. The package manifest records SHA-256 values for the archived files.

## Source map

| Proof component | Main files under `MLEST/HUInfinity/` |
|---|---|
| Concrete first-membership rank model | `LargeSeed.lean`, `LargeSeedRecursion.lean` |
| Cardinal closure and elementary stages | `LargeClosure.lean`, `LargeElementaryClosure.lean`, `LargeStage.lean`, `LargeStageChain.lean` |
| Reservoirs and matching | `LargeReservoir.lean`, `LargeMatching.lean`, `LargeGroundRows.lean`, `LargeReservoirClosure.lean` |
| Entire array | `LargeArrayData.lean`, `LargeArrayConstruction.lean` |
| Actual auxiliary laws | `LargeAuxiliary.lean`, `LargeAuxiliaryTheory.lean`, `LargeAuxiliarySeparation.lean`, `LargeAuxiliaryUniformity.lean` |
| ER shift and exact table | Existing repaired `ERFilter/ERHull/ERCountable/ERCollection`; new `ERReadout.lean`, `LargeERDiagram.lean` |
| Full theory readout | `ERFullReadout.lean` |
| Arithmetic | `LargeFirstPA.lean`, `LargeArithmeticReservoir.lean`, `LargeArithmeticReading.lean`, `LargeArithmeticLaws.lean`, `LargeArithmeticSeeds.lean`, `ERNamedSyntax.lean`, `ERArithmeticReadout.lean` |
| Named recursion and HU | `FirstNNOSyntax.lean`, `LargeNamedNNO.lean`, `ERNamedNNO.lean` |
| Final construction and canonical premise | `EREndpointAssembly.lean`, `ERBound.lean`, `ERFinal.lean` |

## Using the archives

The complete archive includes the original project with the repairs, new proof modules, current proof note, audit sources, and verification logs. Its top-level directory is `Large-Categories-main/`.

The patch archive contains only changed and added files, with that same directory prefix. Apply it over the exact original checkpoint identified above. It does not include dependency caches or compiled binaries.

After extracting the complete archive, or applying the patch to the original checkpoint, run from the project directory:

```bash
lake exe cache get
lake build MLEST.HUInfinity.ERFinal
lake env lean --trust=0 AuditERFinal.lean
```

The cache step can be omitted when the pinned dependencies are already available. Use the targeted build shown above to verify this endpoint and its entire dependency closure. Historical audit documents and logs from the original archive are retained; they are not evidence of new verification runs, and their outstanding-task lists are superseded by this report.
