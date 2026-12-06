import MLEST.Feferman.BitFrames
import MLEST.Feferman.ProofCodes
import Mathlib.Computability.Primrec.List

namespace MLEST.Feferman.BitFrames
open Primrec

private theorem primBit : Primrec₂ Nat.bit := by
  have twice : Primrec (fun p : Bool × Nat => 2 * p.2) :=
    nat_mul.comp (const 2) snd
  exact (Primrec.cond fst (Primrec.succ.comp twice) twice).of_eq (by rintro ⟨b,n⟩; cases b <;> rfl)

theorem primBitsValue : Primrec bitsValue :=
  list_foldr .id (const 0) ((primBit.comp (fst.comp snd) (snd.comp snd)).to₂)

private def advance (p : Nat × List Bool) : Nat × List Bool :=
  if p.1 = 0 then p else (p.1.div2, p.1.bodd :: p.2)

private theorem advance_prim : Primrec advance :=
  ite (Primrec.eq.comp fst (const 0)) .id
    (pair (nat_div2.comp fst) (list_cons.comp (nat_bodd.comp fst) snd))

private theorem advance_bits (k n : Nat) (acc : List Bool) (h : n ≤ k) :
    ((advance^[k]) (n,acc)).2.reverse = acc.reverse ++ n.bits := by
  induction k generalizing n acc with
  | zero =>
    have e : n = 0 := by omega
    subst n
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases eq : n=0
    · subst n
      simpa [advance] using ih 0 acc (Nat.zero_le k)
    · have lt := Nat.binaryRec_decreasing eq
      have bound : n.div2 ≤ k := by omega
      rw [show advance (n,acc) = (n.div2,n.bodd::acc) by simp [advance,eq]]
      rw [ih _ _ bound, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [Nat.bodd_eq_bits_head, Nat.div2_bits_eq_tail]
      cases hb : n.bits with
      | nil => have hzero := bitsValue_bits n; simp [hb,bitsValue] at hzero; exact False.elim (eq hzero.symm)
      | cons b bs => rfl

theorem primNatBits : Primrec Nat.bits := by
  have step : Primrec₂ (fun (_ : Nat) (p : Nat × List Bool) => advance p) :=
    advance_prim.comp₂ Primrec₂.right
  have start : Primrec (fun n : Nat => (n, ([] : List Bool))) := pair .id (const [])
  have iterate := nat_iterate .id start step
  exact (list_reverse.comp (snd.comp iterate)).of_eq (fun n => by
    simpa using advance_bits n n [] le_rfl)

private theorem putBits_repr (bs rest : List Bool) :
    putBits bs rest = bs.flatMap (fun b => [true,b]) ++ false :: rest := by
  induction bs <;> simp [putBits, *]

private theorem primFrame : Primrec (fun n : Nat => putBits n.bits []) :=
  ((list_append.comp
     (list_flatMap primNatBits ((dom_bool (fun b => [true,b])).comp₂ Primrec₂.right))
     (const [false]))).of_eq (fun n => (putBits_repr n.bits []).symm)

private theorem frames_repr (ns : List Nat) : frames ns = ns.flatMap (fun n => putBits n.bits []) := by
  induction ns <;> simp [frames, putBits_repr, *, List.append_assoc]

theorem primEncode : Primrec encode := by
  have hFrames : Primrec frames :=
    (list_flatMap .id (primFrame.comp₂ Primrec₂.right)).of_eq (fun ns => (frames_repr ns).symm)
  exact list_foldr hFrames (const 1) ((primBit.comp (fst.comp snd) (snd.comp snd)).to₂)

private abbrev BitRead := Option (List Bool × List Bool)

-- Keep the readings of a suffix and its immediate tail. On a marker bit,
-- the first bit of the suffix is data and the cached tail supplies the rest.
private def getStep (d : Bool × List Bool × (BitRead × BitRead)) : BitRead × BitRead :=
  let (b, tail, current, next) := d
  (bif b then
    tail.head?.bind fun a => next.map (fun (word,rest) => (a :: word,rest))
   else some ([],tail), current)

private theorem getStep_prim : Primrec getStep := by
  have body : Primrec (fun d : (Bool × List Bool × (BitRead × BitRead)) × Bool =>
      (d.1.2.2.2).map (fun r => (d.2 :: r.1,r.2))) :=
    (option_map (snd.comp (snd.comp (snd.comp fst))) (by
      exact (pair (list_cons.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂))
  have marked : Primrec (fun d : Bool × List Bool × (BitRead × BitRead) =>
      d.2.1.head?.bind (fun a => d.2.2.2.map (fun r => (a::r.1,r.2)))) :=
    option_bind (list_head?.comp (fst.comp snd)) body
  have delimiter : Primrec (fun d : Bool × List Bool × (BitRead × BitRead) =>
      some (([] : List Bool),d.2.1)) :=
    option_some_iff.mpr (pair (const []) (fst.comp snd))
  exact pair (Primrec.cond fst marked delimiter) (fst.comp (snd.comp snd))

private def getBoth (bs : List Bool) : BitRead × BitRead :=
  bs.rec (none,none) (fun b tail ih => getStep (b,tail,ih))

private theorem getBoth_spec (bs : List Bool) :
    getBoth bs = (getBits bs, getBits bs.tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change getStep (b,bs,getBoth bs) = _
    rw [ih]
    cases b <;> cases bs <;> rfl

theorem primGetBits : Primrec getBits := by
  have both : Primrec getBoth :=
    list_rec .id (const (none,none)) (getStep_prim.comp₂ Primrec₂.right)
  exact (fst.comp both).of_eq (fun bs => congrArg Prod.fst (getBoth_spec bs))

private abbrev ParseState := Option (List Bool × List Nat)

private def parseStep (s : ParseState) : ParseState :=
  s.bind fun p =>
    bif p.1.isEmpty then some ([],p.2)
    else (getBits p.1).map (fun r => (r.2,bitsValue r.1 :: p.2))

private theorem parseStep_prim : Primrec parseStep := by
  have empty : Primrec (fun p : List Bool × List Nat => p.1.isEmpty) :=
    (list_casesOn (fst : Primrec (Prod.fst : List Bool × List Nat → List Bool))
      (const true) (const false).to₂).of_eq (fun p => by cases p.1 <;> rfl)
  have marked : Primrec (fun p : List Bool × List Nat =>
      (getBits p.1).map (fun r => (r.2,bitsValue r.1 :: p.2))) :=
    option_map (primGetBits.comp fst)
      ((pair (snd.comp snd) (list_cons.comp (primBitsValue.comp (fst.comp snd)) (snd.comp fst))).to₂)
  have done : Primrec (fun p : List Bool × List Nat => some (([] : List Bool),p.2)) :=
    option_some_iff.mpr (pair (const []) snd)
  exact option_bind₁ (Primrec.cond empty done marked)

private def finish (s : ParseState) : Option (List Nat) :=
  s.bind fun p => bif p.1.isEmpty then some p.2.reverse else none

private theorem finish_prim : Primrec finish := by
  have empty : Primrec (fun p : List Bool × List Nat => p.1.isEmpty) :=
    (list_casesOn (fst : Primrec (Prod.fst : List Bool × List Nat → List Bool))
      (const true) (const false).to₂).of_eq (fun p => by cases p.1 <;> rfl)
  exact option_bind₁ (Primrec.cond empty
    (option_some_iff.mpr (list_reverse.comp snd)) (const none))

private theorem finish_iterate (k : Nat) (bs : List Bool) (acc : List Nat) :
    finish ((parseStep^[k]) (some (bs,acc))) =
      (parse k bs).map (fun ns => acc.reverse ++ ns) := by
  induction k generalizing bs acc with
  | zero => cases bs <;> simp [parse,finish]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil => simpa [parseStep,parse] using ih [] acc
    | cons b bs =>
      cases h : getBits (b :: bs) with
      | none =>
        have stays : (parseStep^[k]) none = none := Function.iterate_fixed (rfl : parseStep none = none) k
        simp [parseStep,parse,h,stays,finish]
      | some pair =>
        obtain ⟨word,rest⟩ := pair
        rw [show parseStep (some (b :: bs,acc)) = some (rest,bitsValue word :: acc) by simp [parseStep,h]]
        rw [ih]
        cases hp : parse k rest <;> simp [parse,h,hp,List.reverse_cons,List.append_assoc,Option.map]

theorem primParse : Primrec₂ parse := by
  have start : Primrec (fun p : Nat × List Bool => (some (p.2,[]) : ParseState)) :=
    option_some_iff.mpr (pair snd (const []))
  have step : Primrec₂ (fun (_ : Nat × List Bool) s => parseStep s) :=
    parseStep_prim.comp₂ Primrec₂.right
  exact (finish_prim.comp (nat_iterate fst start step)).of_eq
    (fun ⟨k,bs⟩ => by simpa using finish_iterate k bs [])

theorem primDecode : Primrec decode := by
  have dropLast : Primrec (@List.dropLast Bool) := by
    refine (list_reverse.comp (list_tail.comp list_reverse)).of_eq ?_
    intro l
    simp
  exact primParse.comp (list_length.comp primNatBits) (dropLast.comp primNatBits)

end MLEST.Feferman.BitFrames

namespace MLEST.Reference.FinalExpanded.Logic

theorem proofNode_primrec : Primrec₂ proofNode :=
  MLEST.Feferman.BitFrames.primEncode.comp₂ Primrec.list_cons

theorem readProofNode_primrec : Primrec readProofNode := by
  have headTail : Primrec (fun l : List Nat =>
      match l with | [] => none | n :: ns => some (n,ns)) :=
    (Primrec.list_casesOn .id (Primrec.const none)
      ((Primrec.option_some_iff.mpr Primrec.snd).to₂)).of_eq (fun l => by cases l <;> rfl)
  exact ((Primrec.option_bind₁ headTail).comp MLEST.Feferman.BitFrames.primDecode).of_eq (fun n => by
    unfold readProofNode
    cases MLEST.Feferman.BitFrames.decode n with
    | none => rfl
    | some l => cases l <;> rfl)

end MLEST.Reference.FinalExpanded.Logic
