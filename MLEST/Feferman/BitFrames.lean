import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Encodable.Basic

namespace MLEST.Feferman.BitFrames

def bitsValue (bs : List Bool) : Nat := bs.foldr Nat.bit 0

theorem bitsValue_bits (n : Nat) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    change Nat.bit b (bitsValue n.bits) = _
    rw [ih]

def putBits : List Bool → List Bool → List Bool
  | [], rest => false :: rest
  | b :: bs, rest => true :: b :: putBits bs rest

def getBits : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: bs => (getBits bs).map (fun (part, rest) => (b :: part, rest))
  | _ => none

theorem getBits_putBits (bs rest : List Bool) :
    getBits (putBits bs rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [putBits,getBits,ih]

def frames : List Nat → List Bool
  | [] => []
  | n :: ns => putBits n.bits (frames ns)

private theorem length_putBits (bs rest : List Bool) :
    rest.length + 1 ≤ (putBits bs rest).length := by
  induction bs <;> simp [putBits] <;> omega

private theorem length_frames (ns : List Nat) : ns.length ≤ (frames ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := length_putBits n.bits (frames ns)
    simp only [frames,List.length_cons]
    omega

def parse : Nat → List Bool → Option (List Nat)
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, b :: bs => do
    let (word,rest) ← getBits (b :: bs)
    let ns ← parse k rest
    pure (bitsValue word :: ns)

theorem parse_frames (ns : List Nat) (k : Nat) (hk : ns.length ≤ k) :
    parse k (frames ns) = some ns := by
  induction ns generalizing k with
  | nil => cases k <;> rfl
  | cons n ns ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have tail := ih k (by simpa using hk)
      have step (b : Bool) (bs : List Bool) (h : putBits n.bits (frames ns) = b :: bs) :
          parse (k+1) (b :: bs) = some (n :: ns) := by
        have read := getBits_putBits n.bits (frames ns)
        rw [h] at read
        simp [parse,read,tail,bitsValue_bits]
      change parse (k+1) (putBits n.bits (frames ns)) = some (n :: ns)
      cases hb : n.bits with
      | nil => simpa [putBits,hb] using step false (frames ns) (by simp [putBits,hb])
      | cons b bs => simpa [putBits,hb] using step true (b :: putBits bs (frames ns)) (by simp [putBits,hb])

private def withSentinel : List Bool → Nat := List.foldr Nat.bit 1

private theorem withSentinel_pos (bs : List Bool) : 0 < withSentinel bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [withSentinel,Nat.bit] at * <;> omega

private theorem withSentinel_bits (bs : List Bool) : (withSentinel bs).bits = bs ++ [true] := by
  induction bs with
  | nil => exact Nat.one_bits
  | cons b bs ih =>
    change (Nat.bit b (withSentinel bs)).bits = _
    rw [Nat.bits_append_bit _ _ (fun h => False.elim (Nat.ne_of_gt (withSentinel_pos bs) h)), ih]
    rfl

def encode (ns : List Nat) : Nat := withSentinel (frames ns)

def decode (n : Nat) : Option (List Nat) :=
  parse n.bits.length n.bits.dropLast

theorem decode_encode (ns : List Nat) : decode (encode ns) = some ns := by
  unfold decode encode
  rw [withSentinel_bits]
  simpa using parse_frames ns ((frames ns ++ [true]).length) (by
    have h := length_frames ns
    simp only [List.length_append,List.length_singleton]
    omega)

@[instance_reducible] def listEncoding (α : Type) [Encodable α] : Encodable (List α) where
  encode xs := encode (xs.map Encodable.encode)
  decode n := (decode n).bind (fun xs => xs.mapM Encodable.decode)
  encodek xs := by
    rw [decode_encode, Option.bind_some]
    induction xs <;> simp [Encodable.encodek, *]

theorem putBits_length (bs rest : List Bool) :
    (putBits bs rest).length = 2 * bs.length + 1 + rest.length := by
  induction bs <;> simp [putBits, *] <;> omega

theorem encode_length (ns : List Nat) :
    (encode ns).bits.length = 1 + (ns.map (fun n => 2 * n.bits.length + 1)).sum := by
  rw [encode, withSentinel_bits]
  have size : (frames ns).length = (ns.map (fun n => 2 * n.bits.length + 1)).sum := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp [frames, putBits_length, ih]
  simp [size, Nat.add_comm]

end MLEST.Feferman.BitFrames
