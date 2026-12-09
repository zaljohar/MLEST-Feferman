# HU-sheafs measurable-cardinal proof

The endpoint in `HUMeasurableFullEndpoint.lean` is
`MLEST.HUInfinity.hu_sheaf_separation_replacement_from_measurable`.
From an explicit measurable-cardinal hypothesis it constructs one
`UnlimitedTheory` model with full first-order HU Separation and Replacement,
the HU set structure and natural numbers object, and left-exact sheafification
into an elementary topos for every represented HU site.

This source archive includes the original MLEST-Feferman-HU base, the
sheafification overlay, the 14 new proof modules, and their recorded fresh
trust-zero check in `verification-measurable/trust-zero.log`.
The final endpoint audit reports `propext`, `Classical.choice`, and `Quot.sound`.
All five verification locks and all seven endpoint-specific semantic audits
passed. The verdict, audit source, checker logs, and Comparator reference
fixture are in `verification-measurable/`. The Comparator ran with Bubblewrap
enabled. NanoDa reported one axiom pretty-printing error and no typechecking
errors.

With the pinned Lean toolchain available, reproduce the check from the
archive root using:

```bash
bash verify-hu-measurable.sh
```

To regenerate the proof exports and run the official Comparator on a Linux host
where Bubblewrap can create user namespaces:

```bash
bash verify-hu-measurable-comparator.sh
```

The ZIP contains the source and check evidence. The pinned toolchain,
dependency caches, compiled modules, and large NDJSON proof exports are
recreated by the scripts.
