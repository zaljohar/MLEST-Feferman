# HU–Erdős–Rado verification replay

The input was the uploaded source archive with SHA-256
6828981944ce5b607e4cc8e80513a0af487ed1e185cff540a0888a464e7accae. The original Lean files were compared byte for byte.
The changes add a statement fixture and seven executable semantic audits,
and repair the verification driver. The mathematical proof files and both
canonical theorem statements are unchanged.

The exact theorem statements are

    MLEST.HUInfinity.hu_two_level_from_ER :
      MLEST.HUInfinity.ER.ERPartitionTheorem →
      MLEST.HUInfinity.HUTwoLevelExists

    MLEST.HUInfinity.hu_feferman_from_ER :
      MLEST.HUInfinity.ER.ERPartitionTheorem →
      MLEST.HUInfinity.HUFefermanModelExists

The hypotheses formalize the finite-target, finite-arity, countable-color
Erdős–Rado partition relation on the initial ordinal of the successor of
beth omega. The standard ZFC partition theorem is mathematical background.
Its proof is outside this Lean project. The axiom reports concern the
conditional developments above.

Run the new driver with the project's pinned Lean 4.36.0 and Mathlib
manifest, together with the bundled proof checkers and bubblewrap.

    bash scripts/check-hu-er.sh /path/to/new/evidence-directory

The current source manifest is
\`verification-hu-er/current-source.sha256\`. The archived manifests
\`HU_ER_SOURCE.sha256\` and \`HU_INFINITY_SOURCE.sha256\` describe the earlier
checkpoint and record pre-repair versions of seven files. The new driver
verifies the current manifest. It runs the two-endpoint trust-zero axiom
inventory, paranoid replay, the four external checkers, and the official
Comparator on the same export. Lean4Lean uses `--config:recDepth=250000 --config:inductiveFuel=50000`.
The default budgets and the initial recursion-only retry exhausted a
checker limit on the exported arithmetic declaration. The configured
run checked 16,553 declarations. The options change checker resource
bounds.
Each external checker is run separately, allowing all four to use their
documented settings. The separate Comparator fixture uses the frozen public predicates. The
semantic audit independently expands the partition hypothesis and witness
quantifiers. The proof fixture shares
the lower-level construction and does not import the submission's
\`ERFinal\` module.

The executable semantic audit covers all seven groups.

1. Syntax and language fidelity checks the shifted formula readout and
   both formulations of the natural number object language.
2. Definitions and theorem-statement fidelity expands the partition
   hypothesis and the countable two-level conclusion, and checks the
   exact table and natural number object.
3. Axiom and schema fidelity checks fixed comprehension, Choice, uniform
   collection, uniformity and reference schema correspondence.
4. Simultaneous construction checks the ground array, the ER frame
   assembly and the all-level candidate. One witness carries the Feferman,
   MRPPT and HU conclusions.
5. Induction and arithmetic checks first-language induction, first PA,
   internal second-order arithmetic and the graph-coded recursion theorem.
6. Dependency and assumption review checks the finite-coloring reduction
   and both final axiom reports.
7. Soundness checks the two-level readout and uses the conditional HU
   witness with the existing soundness theorem for the strengthened
   membership-only reference theory.

The reproducibility check builds the endpoint from the uploaded source on
the pinned dependencies and compares two exact exports of the resulting
environment. The proof exports are omitted from the source-only delivery.
The Comparator validates the named statements and axiom allowlist. The
semantic audit covers the listed properties, including same-carrier
assembly and reference-theory soundness. A separate bundled ETCS theorem
and a proof of the partition premise are outside this scope.

## Recorded verdict

All five verification locks and seven semantic groups passed for the
conditional endpoint. See `verification-hu-er/review-replay/verdict.tsv`.
The logs keep the initial attempts and the passing final checker and
fixture runs separately. The official sandboxed Comparator accepted
both named statements and the solution’s Lean kernel verification.
The fixture uses the same frozen public predicates, with their expanded
types verified separately by the seven-group audit.

The solution export matched byte for byte across the two builds and
repeat exports. The SHA-256 digest is
`8d3a30b01839b65c1771da1aea4bf7c89482ed9e33d43612a17f631649ce1134`.
Both final endpoint axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. NanoDa reported no typechecker
errors and one axiom pretty-printing error.
