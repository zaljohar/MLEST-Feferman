# Manual continuation — explicit directed Kan system (5 December 2026, 19:44 Baghdad request)

Status: UNCOMPILED Lean proof source. This is a strictly additive extension
of `MLEST_Feferman_Manual_Transition_Checkpoint_UNVERIFIED.zip`. It does not
contain the separately reported 19:00 scheduled RightKan.lean archive, which
was not accessible in this session. Both branches should be merged without
overwriting either's files when the Hour01 archive is available.

## New mathematics and exact scope

* `Operational/DirectedKan.lean` defines `StageRep` and `StageValue` as
  extensional binary graph readouts **with a witness of an actual finite
  membership graph code** satisfying `StageNat`. A stage element is not an
  arbitrary external map. Its equality forgets representation labels, not
  representability. The external index is an ordinary metatheoretic Nat.
* `RaiseRel` is precomposition with the selected comparison arrow; `ReadRel`
  is composition with the Kan unit. `raise_rel_rep` uses the exact graph
  closure theorem from the preceding checkpoint. `raise_rel_id` and
  `raise_rel_comp` prove the identity and composition laws on graph values
  from the category laws and actual comparison cocone equations.
* `read_rel_rep`, `read_rel_raise` establish the represented unit readout
  and compatibility with transitions. `unit_factors_of_read` recovers the
  exact unit equation for any represented stage map from equality of readouts.
* `read_rel_eventual` establishes the proposed stronger eventual-agreement
  statement: whenever readouts agree, there is a finite bound above which
  the raised graph values agree at **every** stage with a valid selection.
  This uses the existing concrete mediator uniqueness theorem, not an
  externally assumed equivalence on all maps.
* `tail_factor`, `select_kan_tail` require colimit existence only on a common
  finite tail. The two input categories and functors remain unchanged; no
  skipped-membership uniformity or saturation is asserted.
* `directed_kan_system` instantiates all seven fields of the existing
  `MLESTFeferman.GradedSystem`: represented raising, identity, composition,
  readout, readout compatibility, factorization and eventual uniqueness.
  The stages are indexed by `base + i`. `represented_tail_kan` applies the
  existing direct-limit proof to this actual system, yielding the proposed
  bijection. The direct limit itself is external, as previously agreed.
* `Operational/TailKanEndpoint.lean` introduces `HasTailDirectedKan`, which
  requires represented stage functor and unit laws, exact natural comparison
  graphs, the specified raising and readout equations, and the bijective
  direct-limit descent map. The `all_grade_tail_directed_kan` theorem lifts
  this to arbitrary finite input grades using the existing operational view.
  `strengthened_model_with_tail_directed_kan` retains the previous
  common-model checkpoint and adds this property. It does not replace or
  weaken the previous endpoints.

## Verification and remaining obligations

`bash scripts/check-feferman-directed-kan.sh` verified the four new source
checksums and exited 2 because `lake` is not installed. No new theorem has
been elaborated or kernel checked. The prior proofs are still uncompiled
as well. No fresh five-lock or seven-semantic-audit certification is claimed.
The new audit file lists 17 declarations for the future trust-zero check.
The source and old archive integrity checks are not proof verification.

Next mathematical tasks: naturality of the bijection across represented
changes in H and F; general finite-grade functor categories and structure
categories; full represented Freyd theorem under the agreed completeness,
continuity and solution-family hypotheses; merge and finish the right-Kan
interface; consolidated Feferman endpoint. All model-existence and categorical
proof scripts must be elaborated, fixed as needed and independently verified.
No ordinary single-code Kan uniformization or extra topos goal is required.
