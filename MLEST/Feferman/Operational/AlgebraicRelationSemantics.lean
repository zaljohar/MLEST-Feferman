import MLEST.Feferman.Operational.AlgebraicValueSemantics

/-! The ordinary relational clause reads an actual represented tuple.
The coordinates and values of the tuple are recovered exactly. -/
namespace MLEST.Feferman.Operational.AlgebraicTranslation

open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT

variable {A : Type} {m : Membership A}

theorem relation_realize_iff_exact_tuple (U : GraphModel m)
    {sig ops X R s J : A} (signature : MixedSignature m sig ops)
    (structureValid : MixedValid m sig ops X R) (e : Nat → A)
    (valuation : ∀ i, m 2 (e i) X) (args : AlgArgs A)
    (wellFormed : FormulaWellFormed m sig ops (.rel s J args)) :
    ∃ L : List (A × A), L.map Prod.fst = args.coords ∧
      ((AlgFormula.rel s J args).realize m X R e ↔
        ∃ tuple, Graph2 m R s tuple ∧ MapOn m tuple J X ∧
          ∀ coordinate value, Graph2 m tuple coordinate value ↔ (coordinate,value) ∈ L) := by
  obtain ⟨symbol,_,_,domain,typed⟩ := wellFormed
  obtain ⟨L,coords,_,reads⟩ := args_values_list U signature structureValid e valuation args typed
  refine ⟨L,coords,?_⟩
  constructor
  · rintro ⟨tuple,relation,values⟩
    have map := table_tuple_typed structureValid.1 signature.1 symbol relation
    refine ⟨tuple,relation,map,fun i x => ⟨?_,(reads tuple).mp values i x⟩⟩
    intro h
    have hi : m 2 i J := (graph_endpoints map h).1
    have hmem : i ∈ L.map Prod.fst := coords.symm ▸ (domain i).mpr hi
    obtain ⟨⟨j,y⟩,hy,hij⟩ := List.mem_map.mp hmem
    change j=i at hij
    subst j
    have eq := graph_functional map h ((reads tuple).mp values i y hy)
    exact eq.symm ▸ hy
  · rintro ⟨tuple,relation,_,exactTuple⟩
    exact ⟨tuple,relation,(reads tuple).mpr (fun i x h => (exactTuple i x).mpr h)⟩

end MLEST.Feferman.Operational.AlgebraicTranslation
