module

public import Submission.E101.Additive.PivotData

@[expose] public section

/-! The fixed inner core of `A,B,C,D,D`. A word is written in base three,
most significant digit first. Slot names are *formal keys*, not values
obtained by specializing at some convenient ratio. -/
namespace E101.Terminal.Pivot

inductive Role | A | B | C | D deriving Repr, DecidableEq, Inhabited
open Role
instance : Fintype Role := ⟨{A,B,C,D}, by intro r; cases r <;> decide⟩

set_option maxRecDepth 100000


def Role.num : Role → Nat | A => 0 | B => 1 | C => 2 | D => 3
def Role.count : Role → Nat | D => 63 | _ => 45
abbrev Slot (r : Role) := Fin r.count
abbrev Cell := Fin 225
abbrev Factor := Fin 5

def out (b : Bool) : Role := if b then D else C
def digit (w : Nat) (i : Factor) : Fin 3 := Fin.ofNat 3 (w / 3^(4-i.val))

inductive Atom | zero | one | negOne | z | negZ | zm1 | oneMz | zmz2
  deriving Repr, DecidableEq, Inhabited

/-- The coefficients of `x`, `y`, `x+y`, `x+zy` on a factor. -/
def tag (r : Role) (i : Factor) (d : Fin 3) : Atom := Id.run do
  if d = 0 then return .zero
  let first := d == 1
  match r,i.val with
  | A,0 => return if first then .negOne else .negZ
  | A,1 => return .z
  | A,2 => return if first then .z else .zero
  | A,_ => return if first then .one else .zero
  | B,0 => return .one
  | B,1 => return if first then .negZ else .negOne
  | B,_ => return if first then .zero else .one
  | C,0 => return if first then .zero else .oneMz
  | C,1 => return if first then .zero else .zm1
  | C,2 => return if first then .z else .one
  | C,_ => return .one
  | D,0 => return if first then .zm1 else .zero
  | D,1 => return if first then .zmz2 else .zero
  | D,2 => return .z
  | D,_ => return if first then .one else .z

def word (i : Cell) := words[i.val]?.getD 0
def rep (r : Role) (j : Slot r) := (reps[r.num]?.getD #[])[j.val]?.getD 0
set_option Elab.async false

private def TileInterval {d : ℕ} (p : Fin d → Prop) (lo hi : ℕ) : Prop :=
  ∀ i : Fin d, lo ≤ i.val → i.val < hi → p i

private theorem tileJoin {d l m r : ℕ} {p : Fin d → Prop}
    (a : TileInterval p l m) (b : TileInterval p m r) : TileInterval p l r := by
  intro i hl hr
  rcases lt_or_ge i.val m with h | h
  · exact a i hl h
  · exact b i h hr

private theorem tileAll {d : ℕ} {p : Fin d → Prop}
    (a : TileInterval p 0 d) : ∀ i, p i :=
  fun i => a i (Nat.zero_le _) i.isLt

private theorem tileCheck {d l r : ℕ} [NeZero d] {p : Fin d → Prop}
    (h : ∀ j : Fin (r-l), p (Fin.ofNat d (l+j.val))) : TileInterval p l r := by
  intro i hl hr
  let j : Fin (r-l) := ⟨i.val-l, by omega⟩
  have he : Fin.ofNat d (l+j.val) = i := by
    apply Fin.ext
    change (l+(i.val-l)) % d = i.val
    rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ h j

def tileSlotBound (i : Fin 225) : Prop :=
  ∀ r : Role, (slots[r.num]?.getD #[])[i.val]?.getD 0 < r.count

private theorem tileSlotBound_0 : TileInterval tileSlotBound 0 16 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_16 : TileInterval tileSlotBound 16 32 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_32 : TileInterval tileSlotBound 32 48 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_48 : TileInterval tileSlotBound 48 64 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_64 : TileInterval tileSlotBound 64 80 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_80 : TileInterval tileSlotBound 80 96 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_96 : TileInterval tileSlotBound 96 112 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_112 : TileInterval tileSlotBound 112 128 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_128 : TileInterval tileSlotBound 128 144 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_144 : TileInterval tileSlotBound 144 160 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_160 : TileInterval tileSlotBound 160 176 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_176 : TileInterval tileSlotBound 176 192 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_192 : TileInterval tileSlotBound 192 208 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_208 : TileInterval tileSlotBound 208 224 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

private theorem tileSlotBound_224 : TileInterval tileSlotBound 224 225 := by
  apply tileCheck
  unfold tileSlotBound
  decide +kernel

theorem tileSlotBoundAll : ∀ i, tileSlotBound i :=
  tileAll (tileJoin (tileJoin (tileJoin tileSlotBound_0
    (tileJoin tileSlotBound_16
    tileSlotBound_32))
    (tileJoin (tileJoin tileSlotBound_48
    tileSlotBound_64)
    (tileJoin tileSlotBound_80
    tileSlotBound_96)))
    (tileJoin (tileJoin (tileJoin tileSlotBound_112
    tileSlotBound_128)
    (tileJoin tileSlotBound_144
    tileSlotBound_160))
    (tileJoin (tileJoin tileSlotBound_176
    tileSlotBound_192)
    (tileJoin tileSlotBound_208
    tileSlotBound_224))))

def slot (r : Role) (i : Cell) : Slot r :=
  ⟨(slots[r.num]?.getD #[])[i.val]?.getD 0, tileSlotBoundAll i r⟩
def key (r : Role) (j : Slot r) (a : Factor) := tag r a (digit (rep r j) a)

private def tileKey (i : Fin 225) : Prop :=
  ∀ (r : Role) (a : Factor), key r (slot r i) a = tag r a (digit (word i) a)

private theorem tileKey_0 : TileInterval tileKey 0 6 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_6 : TileInterval tileKey 6 12 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_12 : TileInterval tileKey 12 18 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_18 : TileInterval tileKey 18 24 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_24 : TileInterval tileKey 24 30 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_30 : TileInterval tileKey 30 36 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_36 : TileInterval tileKey 36 42 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_42 : TileInterval tileKey 42 48 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_48 : TileInterval tileKey 48 54 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_54 : TileInterval tileKey 54 60 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_60 : TileInterval tileKey 60 66 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_66 : TileInterval tileKey 66 72 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_72 : TileInterval tileKey 72 78 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_78 : TileInterval tileKey 78 84 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_84 : TileInterval tileKey 84 90 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_90 : TileInterval tileKey 90 96 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_96 : TileInterval tileKey 96 102 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_102 : TileInterval tileKey 102 108 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_108 : TileInterval tileKey 108 114 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_114 : TileInterval tileKey 114 120 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_120 : TileInterval tileKey 120 126 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_126 : TileInterval tileKey 126 132 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_132 : TileInterval tileKey 132 138 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_138 : TileInterval tileKey 138 144 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_144 : TileInterval tileKey 144 150 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_150 : TileInterval tileKey 150 156 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_156 : TileInterval tileKey 156 162 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_162 : TileInterval tileKey 162 168 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_168 : TileInterval tileKey 168 174 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_174 : TileInterval tileKey 174 180 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_180 : TileInterval tileKey 180 186 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_186 : TileInterval tileKey 186 192 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_192 : TileInterval tileKey 192 198 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_198 : TileInterval tileKey 198 204 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_204 : TileInterval tileKey 204 210 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_210 : TileInterval tileKey 210 216 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_216 : TileInterval tileKey 216 222 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKey_222 : TileInterval tileKey 222 225 := by
  apply tileCheck
  unfold tileKey
  decide +kernel

private theorem tileKeyAll : ∀ i, tileKey i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin (tileJoin tileKey_0
    tileKey_6)
    (tileJoin tileKey_12
    tileKey_18))
    (tileJoin (tileJoin tileKey_24
    tileKey_30)
    (tileJoin tileKey_36
    (tileJoin tileKey_42
    tileKey_48))))
    (tileJoin (tileJoin (tileJoin tileKey_54
    tileKey_60)
    (tileJoin tileKey_66
    (tileJoin tileKey_72
    tileKey_78)))
    (tileJoin (tileJoin tileKey_84
    tileKey_90)
    (tileJoin tileKey_96
    (tileJoin tileKey_102
    tileKey_108)))))
    (tileJoin (tileJoin (tileJoin (tileJoin tileKey_114
    tileKey_120)
    (tileJoin tileKey_126
    tileKey_132))
    (tileJoin (tileJoin tileKey_138
    tileKey_144)
    (tileJoin tileKey_150
    (tileJoin tileKey_156
    tileKey_162))))
    (tileJoin (tileJoin (tileJoin tileKey_168
    tileKey_174)
    (tileJoin tileKey_180
    (tileJoin tileKey_186
    tileKey_192)))
    (tileJoin (tileJoin tileKey_198
    tileKey_204)
    (tileJoin tileKey_210
    (tileJoin tileKey_216
    tileKey_222))))))

theorem key_slot (r : Role) (i : Cell) (a : Factor) :
    key r (slot r i) a = tag r a (digit (word i) a) := tileKeyAll i r a

/-- In the untrimmed product a fiber size is the product of its five
per-factor multiplicities. A wire is a leaf exactly when none repeat. -/
def passes (w : Nat) := decide (∀ r : Role, ∃ i : Factor, ∃ e : Fin 3,
  e ≠ digit w i ∧ tag r i e = tag r i (digit w i))

private def tileKeep (w : ℕ) : Bool :=
  (#[true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true] : Array Bool)[w]?.getD false

private def tilePass (i : Fin 243) : Prop :=
  passes i.val = tileKeep i.val

private theorem tilePass_0 : TileInterval tilePass 0 6 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_6 : TileInterval tilePass 6 12 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_12 : TileInterval tilePass 12 18 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_18 : TileInterval tilePass 18 24 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_24 : TileInterval tilePass 24 30 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_30 : TileInterval tilePass 30 36 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_36 : TileInterval tilePass 36 42 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_42 : TileInterval tilePass 42 48 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_48 : TileInterval tilePass 48 54 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_54 : TileInterval tilePass 54 60 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_60 : TileInterval tilePass 60 66 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_66 : TileInterval tilePass 66 72 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_72 : TileInterval tilePass 72 78 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_78 : TileInterval tilePass 78 84 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_84 : TileInterval tilePass 84 90 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_90 : TileInterval tilePass 90 96 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_96 : TileInterval tilePass 96 102 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_102 : TileInterval tilePass 102 108 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_108 : TileInterval tilePass 108 114 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_114 : TileInterval tilePass 114 120 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_120 : TileInterval tilePass 120 126 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_126 : TileInterval tilePass 126 132 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_132 : TileInterval tilePass 132 138 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_138 : TileInterval tilePass 138 144 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_144 : TileInterval tilePass 144 150 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_150 : TileInterval tilePass 150 156 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_156 : TileInterval tilePass 156 162 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_162 : TileInterval tilePass 162 168 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_168 : TileInterval tilePass 168 174 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_174 : TileInterval tilePass 174 180 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_180 : TileInterval tilePass 180 186 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_186 : TileInterval tilePass 186 192 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_192 : TileInterval tilePass 192 198 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_198 : TileInterval tilePass 198 204 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_204 : TileInterval tilePass 204 210 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_210 : TileInterval tilePass 210 216 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_216 : TileInterval tilePass 216 222 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_222 : TileInterval tilePass 222 228 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_228 : TileInterval tilePass 228 234 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_234 : TileInterval tilePass 234 240 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePass_240 : TileInterval tilePass 240 243 := by
  apply tileCheck
  unfold tilePass
  decide +kernel

private theorem tilePassAll : ∀ i, tilePass i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin (tileJoin tilePass_0
    tilePass_6)
    (tileJoin tilePass_12
    (tileJoin tilePass_18
    tilePass_24)))
    (tileJoin (tileJoin tilePass_30
    tilePass_36)
    (tileJoin tilePass_42
    (tileJoin tilePass_48
    tilePass_54))))
    (tileJoin (tileJoin (tileJoin tilePass_60
    tilePass_66)
    (tileJoin tilePass_72
    (tileJoin tilePass_78
    tilePass_84)))
    (tileJoin (tileJoin tilePass_90
    tilePass_96)
    (tileJoin tilePass_102
    (tileJoin tilePass_108
    tilePass_114)))))
    (tileJoin (tileJoin (tileJoin (tileJoin tilePass_120
    tilePass_126)
    (tileJoin tilePass_132
    (tileJoin tilePass_138
    tilePass_144)))
    (tileJoin (tileJoin tilePass_150
    tilePass_156)
    (tileJoin tilePass_162
    (tileJoin tilePass_168
    tilePass_174))))
    (tileJoin (tileJoin (tileJoin tilePass_180
    tilePass_186)
    (tileJoin tilePass_192
    (tileJoin tilePass_198
    tilePass_204)))
    (tileJoin (tileJoin tilePass_210
    (tileJoin tilePass_216
    tilePass_222))
    (tileJoin tilePass_228
    (tileJoin tilePass_234
    tilePass_240))))))

theorem trimmed_words : words.toList = (List.range 243).filter passes := by
  have he : (List.range 243).filter passes = (List.range 243).filter tileKeep := by
    apply List.filter_congr
    intro w hw
    exact tilePassAll ⟨w, List.mem_range.mp hw⟩
  rw [he]
  decide +kernel

private def tileWitness (r : Role) (j : Slot r) : Cell × Cell :=
  let p := ((twoSites[r.num]?.getD #[])[j.val]?).getD (0,0)
  (Fin.ofNat 225 p.1, Fin.ofNat 225 p.2)

private def tileStableA (i : Fin 45) : Prop :=
  (tileWitness A i).1 ≠ (tileWitness A i).2 ∧
  (slot A (tileWitness A i).1).val = i.val ∧
  (slot A (tileWitness A i).2).val = i.val

private theorem tileStableA_0 : TileInterval tileStableA 0 10 := by
  apply tileCheck
  unfold tileStableA
  decide +kernel

private theorem tileStableA_10 : TileInterval tileStableA 10 20 := by
  apply tileCheck
  unfold tileStableA
  decide +kernel

private theorem tileStableA_20 : TileInterval tileStableA 20 30 := by
  apply tileCheck
  unfold tileStableA
  decide +kernel

private theorem tileStableA_30 : TileInterval tileStableA 30 40 := by
  apply tileCheck
  unfold tileStableA
  decide +kernel

private theorem tileStableA_40 : TileInterval tileStableA 40 45 := by
  apply tileCheck
  unfold tileStableA
  decide +kernel

private theorem tileStableAAll : ∀ i, tileStableA i :=
  tileAll (tileJoin (tileJoin tileStableA_0
    tileStableA_10)
    (tileJoin tileStableA_20
    (tileJoin tileStableA_30
    tileStableA_40)))

private def tileStableB (i : Fin 45) : Prop :=
  (tileWitness B i).1 ≠ (tileWitness B i).2 ∧
  (slot B (tileWitness B i).1).val = i.val ∧
  (slot B (tileWitness B i).2).val = i.val

private theorem tileStableB_0 : TileInterval tileStableB 0 10 := by
  apply tileCheck
  unfold tileStableB
  decide +kernel

private theorem tileStableB_10 : TileInterval tileStableB 10 20 := by
  apply tileCheck
  unfold tileStableB
  decide +kernel

private theorem tileStableB_20 : TileInterval tileStableB 20 30 := by
  apply tileCheck
  unfold tileStableB
  decide +kernel

private theorem tileStableB_30 : TileInterval tileStableB 30 40 := by
  apply tileCheck
  unfold tileStableB
  decide +kernel

private theorem tileStableB_40 : TileInterval tileStableB 40 45 := by
  apply tileCheck
  unfold tileStableB
  decide +kernel

private theorem tileStableBAll : ∀ i, tileStableB i :=
  tileAll (tileJoin (tileJoin tileStableB_0
    tileStableB_10)
    (tileJoin tileStableB_20
    (tileJoin tileStableB_30
    tileStableB_40)))

private def tileStableC (i : Fin 45) : Prop :=
  (tileWitness C i).1 ≠ (tileWitness C i).2 ∧
  (slot C (tileWitness C i).1).val = i.val ∧
  (slot C (tileWitness C i).2).val = i.val

private theorem tileStableC_0 : TileInterval tileStableC 0 10 := by
  apply tileCheck
  unfold tileStableC
  decide +kernel

private theorem tileStableC_10 : TileInterval tileStableC 10 20 := by
  apply tileCheck
  unfold tileStableC
  decide +kernel

private theorem tileStableC_20 : TileInterval tileStableC 20 30 := by
  apply tileCheck
  unfold tileStableC
  decide +kernel

private theorem tileStableC_30 : TileInterval tileStableC 30 40 := by
  apply tileCheck
  unfold tileStableC
  decide +kernel

private theorem tileStableC_40 : TileInterval tileStableC 40 45 := by
  apply tileCheck
  unfold tileStableC
  decide +kernel

private theorem tileStableCAll : ∀ i, tileStableC i :=
  tileAll (tileJoin (tileJoin tileStableC_0
    tileStableC_10)
    (tileJoin tileStableC_20
    (tileJoin tileStableC_30
    tileStableC_40)))

private def tileStableD (i : Fin 63) : Prop :=
  (tileWitness D i).1 ≠ (tileWitness D i).2 ∧
  (slot D (tileWitness D i).1).val = i.val ∧
  (slot D (tileWitness D i).2).val = i.val

private theorem tileStableD_0 : TileInterval tileStableD 0 10 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_10 : TileInterval tileStableD 10 20 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_20 : TileInterval tileStableD 20 30 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_30 : TileInterval tileStableD 30 40 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_40 : TileInterval tileStableD 40 50 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_50 : TileInterval tileStableD 50 60 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableD_60 : TileInterval tileStableD 60 63 := by
  apply tileCheck
  unfold tileStableD
  decide +kernel

private theorem tileStableDAll : ∀ i, tileStableD i :=
  tileAll (tileJoin (tileJoin tileStableD_0
    (tileJoin tileStableD_10
    tileStableD_20))
    (tileJoin (tileJoin tileStableD_30
    tileStableD_40)
    (tileJoin tileStableD_50
    tileStableD_60)))

theorem core_stable (r : Role) (j : Slot r) : ∃ i k : Cell, i ≠ k ∧ slot r i = j ∧ slot r k = j := by
  refine ⟨(tileWitness r j).1,(tileWitness r j).2,?_⟩
  cases r
  · have h := tileStableAAll j
    unfold tileStableA at h
    exact ⟨h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
  · have h := tileStableBAll j
    unfold tileStableB at h
    exact ⟨h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
  · have h := tileStableCAll j
    unfold tileStableC at h
    exact ⟨h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
  · have h := tileStableDAll j
    unfold tileStableD at h
    exact ⟨h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩

private def tileInjA (i : Fin 45) : Prop :=
  ∀ j : Fin 45, List.ofFn (key A i) = List.ofFn (key A j) → i.val = j.val

private theorem tileInjA_0 : TileInterval tileInjA 0 3 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_3 : TileInterval tileInjA 3 6 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_6 : TileInterval tileInjA 6 9 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_9 : TileInterval tileInjA 9 12 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_12 : TileInterval tileInjA 12 15 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_15 : TileInterval tileInjA 15 18 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_18 : TileInterval tileInjA 18 21 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_21 : TileInterval tileInjA 21 24 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_24 : TileInterval tileInjA 24 27 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_27 : TileInterval tileInjA 27 30 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_30 : TileInterval tileInjA 30 33 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_33 : TileInterval tileInjA 33 36 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_36 : TileInterval tileInjA 36 39 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_39 : TileInterval tileInjA 39 42 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjA_42 : TileInterval tileInjA 42 45 := by
  apply tileCheck
  unfold tileInjA
  decide +kernel

private theorem tileInjAAll : ∀ i, tileInjA i :=
  tileAll (tileJoin (tileJoin (tileJoin tileInjA_0
    (tileJoin tileInjA_3
    tileInjA_6))
    (tileJoin (tileJoin tileInjA_9
    tileInjA_12)
    (tileJoin tileInjA_15
    tileInjA_18)))
    (tileJoin (tileJoin (tileJoin tileInjA_21
    tileInjA_24)
    (tileJoin tileInjA_27
    tileInjA_30))
    (tileJoin (tileJoin tileInjA_33
    tileInjA_36)
    (tileJoin tileInjA_39
    tileInjA_42))))

private def tileInjB (i : Fin 45) : Prop :=
  ∀ j : Fin 45, List.ofFn (key B i) = List.ofFn (key B j) → i.val = j.val

private theorem tileInjB_0 : TileInterval tileInjB 0 3 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_3 : TileInterval tileInjB 3 6 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_6 : TileInterval tileInjB 6 9 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_9 : TileInterval tileInjB 9 12 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_12 : TileInterval tileInjB 12 15 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_15 : TileInterval tileInjB 15 18 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_18 : TileInterval tileInjB 18 21 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_21 : TileInterval tileInjB 21 24 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_24 : TileInterval tileInjB 24 27 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_27 : TileInterval tileInjB 27 30 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_30 : TileInterval tileInjB 30 33 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_33 : TileInterval tileInjB 33 36 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_36 : TileInterval tileInjB 36 39 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_39 : TileInterval tileInjB 39 42 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjB_42 : TileInterval tileInjB 42 45 := by
  apply tileCheck
  unfold tileInjB
  decide +kernel

private theorem tileInjBAll : ∀ i, tileInjB i :=
  tileAll (tileJoin (tileJoin (tileJoin tileInjB_0
    (tileJoin tileInjB_3
    tileInjB_6))
    (tileJoin (tileJoin tileInjB_9
    tileInjB_12)
    (tileJoin tileInjB_15
    tileInjB_18)))
    (tileJoin (tileJoin (tileJoin tileInjB_21
    tileInjB_24)
    (tileJoin tileInjB_27
    tileInjB_30))
    (tileJoin (tileJoin tileInjB_33
    tileInjB_36)
    (tileJoin tileInjB_39
    tileInjB_42))))

private def tileInjC (i : Fin 45) : Prop :=
  ∀ j : Fin 45, List.ofFn (key C i) = List.ofFn (key C j) → i.val = j.val

private theorem tileInjC_0 : TileInterval tileInjC 0 3 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_3 : TileInterval tileInjC 3 6 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_6 : TileInterval tileInjC 6 9 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_9 : TileInterval tileInjC 9 12 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_12 : TileInterval tileInjC 12 15 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_15 : TileInterval tileInjC 15 18 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_18 : TileInterval tileInjC 18 21 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_21 : TileInterval tileInjC 21 24 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_24 : TileInterval tileInjC 24 27 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_27 : TileInterval tileInjC 27 30 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_30 : TileInterval tileInjC 30 33 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_33 : TileInterval tileInjC 33 36 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_36 : TileInterval tileInjC 36 39 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_39 : TileInterval tileInjC 39 42 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjC_42 : TileInterval tileInjC 42 45 := by
  apply tileCheck
  unfold tileInjC
  decide +kernel

private theorem tileInjCAll : ∀ i, tileInjC i :=
  tileAll (tileJoin (tileJoin (tileJoin tileInjC_0
    (tileJoin tileInjC_3
    tileInjC_6))
    (tileJoin (tileJoin tileInjC_9
    tileInjC_12)
    (tileJoin tileInjC_15
    tileInjC_18)))
    (tileJoin (tileJoin (tileJoin tileInjC_21
    tileInjC_24)
    (tileJoin tileInjC_27
    tileInjC_30))
    (tileJoin (tileJoin tileInjC_33
    tileInjC_36)
    (tileJoin tileInjC_39
    tileInjC_42))))

private def tileInjD (i : Fin 63) : Prop :=
  ∀ j : Fin 63, List.ofFn (key D i) = List.ofFn (key D j) → i.val = j.val

private theorem tileInjD_0 : TileInterval tileInjD 0 3 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_3 : TileInterval tileInjD 3 6 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_6 : TileInterval tileInjD 6 9 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_9 : TileInterval tileInjD 9 12 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_12 : TileInterval tileInjD 12 15 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_15 : TileInterval tileInjD 15 18 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_18 : TileInterval tileInjD 18 21 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_21 : TileInterval tileInjD 21 24 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_24 : TileInterval tileInjD 24 27 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_27 : TileInterval tileInjD 27 30 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_30 : TileInterval tileInjD 30 33 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_33 : TileInterval tileInjD 33 36 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_36 : TileInterval tileInjD 36 39 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_39 : TileInterval tileInjD 39 42 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_42 : TileInterval tileInjD 42 45 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_45 : TileInterval tileInjD 45 48 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_48 : TileInterval tileInjD 48 51 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_51 : TileInterval tileInjD 51 54 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_54 : TileInterval tileInjD 54 57 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_57 : TileInterval tileInjD 57 60 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjD_60 : TileInterval tileInjD 60 63 := by
  apply tileCheck
  unfold tileInjD
  decide +kernel

private theorem tileInjDAll : ∀ i, tileInjD i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin tileInjD_0
    tileInjD_3)
    (tileJoin tileInjD_6
    (tileJoin tileInjD_9
    tileInjD_12)))
    (tileJoin (tileJoin tileInjD_15
    tileInjD_18)
    (tileJoin tileInjD_21
    (tileJoin tileInjD_24
    tileInjD_27))))
    (tileJoin (tileJoin (tileJoin tileInjD_30
    tileInjD_33)
    (tileJoin tileInjD_36
    (tileJoin tileInjD_39
    tileInjD_42)))
    (tileJoin (tileJoin tileInjD_45
    (tileJoin tileInjD_48
    tileInjD_51))
    (tileJoin tileInjD_54
    (tileJoin tileInjD_57
    tileInjD_60)))))

theorem key_inj (r : Role) {i j : Slot r} (h : ∀ f, key r i f = key r j f) : i = j := by
  cases r
  · exact Fin.ext (tileInjAAll i j (congrArg List.ofFn (funext h)))
  · exact Fin.ext (tileInjBAll i j (congrArg List.ofFn (funext h)))
  · exact Fin.ext (tileInjCAll i j (congrArg List.ofFn (funext h)))
  · exact Fin.ext (tileInjDAll i j (congrArg List.ofFn (funext h)))

def pairSites (b : Bool) (j : Slot (out b)) : Cell × Cell :=
  let p := ((fibers[b.toNat]?.getD #[])[j.val]?).getD (0,0)
  (Fin.ofNat 225 p.1, Fin.ofNat 225 p.2)

private def tilePairfalse (i : Fin 45) : Prop :=
  (slot (out false) (pairSites false i).1).val = i.val ∧
  (slot (out false) (pairSites false i).2).val = i.val ∧
  slot B (pairSites false i).1 ≠ slot B (pairSites false i).2

private theorem tilePairfalse_0 : TileInterval tilePairfalse 0 10 := by
  apply tileCheck
  unfold tilePairfalse
  decide +kernel

private theorem tilePairfalse_10 : TileInterval tilePairfalse 10 20 := by
  apply tileCheck
  unfold tilePairfalse
  decide +kernel

private theorem tilePairfalse_20 : TileInterval tilePairfalse 20 30 := by
  apply tileCheck
  unfold tilePairfalse
  decide +kernel

private theorem tilePairfalse_30 : TileInterval tilePairfalse 30 40 := by
  apply tileCheck
  unfold tilePairfalse
  decide +kernel

private theorem tilePairfalse_40 : TileInterval tilePairfalse 40 45 := by
  apply tileCheck
  unfold tilePairfalse
  decide +kernel

private theorem tilePairfalseAll : ∀ i, tilePairfalse i :=
  tileAll (tileJoin (tileJoin tilePairfalse_0
    tilePairfalse_10)
    (tileJoin tilePairfalse_20
    (tileJoin tilePairfalse_30
    tilePairfalse_40)))

private def tilePairtrue (i : Fin 63) : Prop :=
  (slot (out true) (pairSites true i).1).val = i.val ∧
  (slot (out true) (pairSites true i).2).val = i.val ∧
  slot B (pairSites true i).1 ≠ slot B (pairSites true i).2

private theorem tilePairtrue_0 : TileInterval tilePairtrue 0 10 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_10 : TileInterval tilePairtrue 10 20 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_20 : TileInterval tilePairtrue 20 30 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_30 : TileInterval tilePairtrue 30 40 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_40 : TileInterval tilePairtrue 40 50 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_50 : TileInterval tilePairtrue 50 60 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrue_60 : TileInterval tilePairtrue 60 63 := by
  apply tileCheck
  unfold tilePairtrue
  decide +kernel

private theorem tilePairtrueAll : ∀ i, tilePairtrue i :=
  tileAll (tileJoin (tileJoin tilePairtrue_0
    (tileJoin tilePairtrue_10
    tilePairtrue_20))
    (tileJoin (tileJoin tilePairtrue_30
    tilePairtrue_40)
    (tileJoin tilePairtrue_50
    tilePairtrue_60)))

theorem pairSites_spec (b : Bool) (j : Slot (out b)) :
    let (u,v) := pairSites b j
    slot (out b) u = j ∧ slot (out b) v = j ∧ slot B u ≠ slot B v := by
  cases b
  · have h := tilePairfalseAll j
    unfold tilePairfalse at h
    exact ⟨Fin.ext h.1, Fin.ext h.2.1, h.2.2⟩
  · have h := tilePairtrueAll j
    unfold tilePairtrue at h
    exact ⟨Fin.ext h.1, Fin.ext h.2.1, h.2.2⟩

def triple (i : Fin 234) : Bool × Cell × Cell × Cell :=
  let (r,u,v,w) := triples[i.val]?.getD (2,0,0,0)
  (r == 3, Fin.ofNat 225 u, Fin.ofNat 225 v, Fin.ofNat 225 w)

private def tileTriple (i : Fin 234) : Prop :=
  let (b,u,v,w) := triple i
  slot (out b) u = slot (out b) w ∧ slot (out b) v = slot (out b) w

private theorem tileTriple_0 : TileInterval tileTriple 0 12 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_12 : TileInterval tileTriple 12 24 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_24 : TileInterval tileTriple 24 36 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_36 : TileInterval tileTriple 36 48 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_48 : TileInterval tileTriple 48 60 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_60 : TileInterval tileTriple 60 72 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_72 : TileInterval tileTriple 72 84 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_84 : TileInterval tileTriple 84 96 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_96 : TileInterval tileTriple 96 108 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_108 : TileInterval tileTriple 108 120 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_120 : TileInterval tileTriple 120 132 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_132 : TileInterval tileTriple 132 144 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_144 : TileInterval tileTriple 144 156 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_156 : TileInterval tileTriple 156 168 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_168 : TileInterval tileTriple 168 180 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_180 : TileInterval tileTriple 180 192 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_192 : TileInterval tileTriple 192 204 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_204 : TileInterval tileTriple 204 216 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_216 : TileInterval tileTriple 216 228 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTriple_228 : TileInterval tileTriple 228 234 := by
  apply tileCheck
  unfold tileTriple
  decide +kernel

private theorem tileTripleAll : ∀ i, tileTriple i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin tileTriple_0
    tileTriple_12)
    (tileJoin tileTriple_24
    (tileJoin tileTriple_36
    tileTriple_48)))
    (tileJoin (tileJoin tileTriple_60
    tileTriple_72)
    (tileJoin tileTriple_84
    (tileJoin tileTriple_96
    tileTriple_108))))
    (tileJoin (tileJoin (tileJoin tileTriple_120
    tileTriple_132)
    (tileJoin tileTriple_144
    (tileJoin tileTriple_156
    tileTriple_168)))
    (tileJoin (tileJoin tileTriple_180
    tileTriple_192)
    (tileJoin tileTriple_204
    (tileJoin tileTriple_216
    tileTriple_228)))))

theorem triple_spec (i : Fin 234) :
    let (b,u,v,w) := triple i
    slot (out b) u = slot (out b) w ∧ slot (out b) v = slot (out b) w := tileTripleAll i

end E101.Terminal.Pivot
