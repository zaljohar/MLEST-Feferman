# Checked large Erdős–Rado construction

Start with `HU_ER_CONSTRUCTION_CHECKED.md` for the proof, exact scope, and source guide, and `HU_ER_VERIFICATION.md` for the build and axiom audit.

The final module is `MLEST/HUInfinity/ERFinal.lean`.

```lean
hu_feferman_from_ER
  (H : ER.ERPartitionTheorem) : HUFefermanModelExists
```

The ground array, assignments, exact table, arithmetic, and HU NNO are constructed. The sole remaining explicit mathematical input is the finite-target, countable-color Erdős–Rado partition statement at `(beth omega)^+`. Its proof has not been added to Lean or declared as a new axiom.

```bash
lake build MLEST.HUInfinity.ERFinal
lake env lean --trust=0 AuditERFinal.lean
```

Keep the supplied Lean toolchain and dependency manifest. This package retains historical checkpoint notes; their old outstanding-task lists are superseded by the checked theorem and current verification report.
