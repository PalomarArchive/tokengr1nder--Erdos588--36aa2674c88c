module

public import Submission.E101.Additive.PivotPhysical

@[expose] public section

/-! Independent combinatorial checks linking the address tables to the
five displacements and the first-two-sites convention in the finite test. -/
namespace E101.Terminal.Pivot
open Role
set_option maxRecDepth 100000


/-- Cartesian displacements of one corner, before forming any packet key. -/
def corner (z : ℝ) (f : Factor) (d : Fin 3) : ℝ × ℝ :=
  if d=0 then (0,0) else match f.val with
  | 0 => if d=1 then (-1,1) else (-z,1)
  | 1 => if d=1 then (z,-z) else (z,-1)
  | 2 => if d=1 then (z,0) else (0,1)
  | _ => if d=1 then (1,0) else (0,1)

theorem corner_tags (p : Point ℝ) (f : Factor) (d : Fin 3) :
    (p.eval (tag A f d).val,p.eval (tag B f d).val) = corner p.z f d := by
  fin_cases f <;> fin_cases d <;> rfl

theorem physical_site (p : Point ℝ) (i : Cell) :
    let c f := corner p.z f (digit (word i) f)
    p.eval (x i) = p.s + ∑ f, (c f).1 * p.h f ∧ p.eval (y i) = p.t + ∑ f, (c f).2 * p.h f := by
  intro c
  simp [x,y,level,levelAt,sum5,phi,key_slot,Fin.sum_univ_succ,c,← corner_tags,Point.eval,start]
  constructor <;> ring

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

theorem word_enumeration : List.ofFn word = (List.range 243).filter passes := by
  rw [← trimmed_words]
  have hs : words.size = 225 := by decide +kernel
  apply List.ext_getElem
  · rw [List.length_ofFn, Array.length_toList, hs]
  · intro i _ hi
    have h : i < words.size := hi
    rw [List.getElem_ofFn, Array.getElem_toList]
    exact congrArg (fun o : Option ℕ => o.getD 0) (getElem?_pos words i h)

private def tileIndexData : Array (List (ℕ × ℕ)) := #[
  [(0,0),(1,2),(2,6),(3,8),(4,17),(5,19),(6,23)],
  [(0,1),(2,7),(4,18),(6,24)],
  [(0,3),(1,5),(4,20),(5,22)],
  [(0,4),(4,21)],
  [(0,9),(1,11),(2,14),(3,16)],
  [(0,10),(2,15)],
  [(0,12),(1,13)],
  [(7,25),(8,27),(9,31),(10,33),(11,43),(12,45),(13,49),(14,51),(15,53),(16,57),(17,59),(18,69),(19,71),(20,75)],
  [(7,26),(9,32),(11,44),(13,50),(14,52),(16,58),(18,70),(20,76)],
  [(7,28),(8,30),(11,46),(12,48),(14,54),(15,56),(18,72),(19,74)],
  [(7,29),(11,47),(14,55),(18,73)],
  [(7,34),(8,36),(9,40),(10,42),(14,60),(15,62),(16,66),(17,68)],
  [(7,35),(9,41),(14,61),(16,67)],
  [(7,37),(8,39),(14,63),(15,65)],
  [(7,38),(14,64)],
  [(21,77),(22,79),(23,83),(24,85),(25,94),(26,96),(27,100),(28,102)],
  [(21,78),(23,84),(25,95),(27,101)],
  [(21,80),(22,82),(25,97),(26,99)],
  [(21,81),(25,98)],
  [(21,86),(22,88),(23,91),(24,93)],
  [(21,87),(23,92)],
  [(21,89),(22,90)],
  [(29,103),(30,105),(31,109),(32,111),(37,130),(38,132),(39,136),(40,138)],
  [(29,104),(31,110),(37,131),(39,137)],
  [(29,106),(30,108),(37,133),(38,135)],
  [(29,107),(37,134)],
  [(33,112),(34,114),(35,118),(36,120),(37,121),(38,123),(39,127),(40,129),(41,139),(42,141),(43,145),(44,147)],
  [(33,113),(35,119),(37,122),(39,128),(41,140),(43,146)],
  [(33,115),(34,117),(37,124),(38,126),(41,142),(42,144)],
  [(33,116),(37,125),(41,143)],
  [(21,148),(22,150),(23,154),(24,156),(25,165),(26,167),(27,171),(28,173)],
  [(21,149),(23,155),(25,166),(27,172)],
  [(21,151),(22,153),(25,168),(26,170)],
  [(21,152),(25,169)],
  [(21,157),(22,159),(23,162),(24,164)],
  [(21,158),(23,163)],
  [(21,160),(22,161)],
  [(29,174),(30,176),(31,180),(32,182),(33,192),(34,194),(35,198),(36,200),(38,202),(39,206),(40,208),(42,218),(43,222),(44,224)],
  [(29,175),(31,181),(33,193),(35,199),(37,201),(39,207),(41,217),(43,223)],
  [(29,177),(30,179),(33,195),(34,197),(37,203),(38,205),(41,219),(42,221)],
  [(29,178),(33,196),(37,204),(41,220)],
  [(29,183),(30,185),(31,189),(32,191),(38,210),(39,214),(40,216)],
  [(29,184),(31,190),(37,209),(39,215)],
  [(29,186),(30,188),(37,211),(38,213)],
  [(29,187),(37,212)]]

private def tileIndex (p : Slot A × Slot B) : ℕ :=
  ((tileIndexData[p.1.val]?.getD []).lookup p.2.val).getD 0

private def tileLeftInverse (i : Fin 225) : Prop :=
  tileIndex (slot A i,slot B i) = i.val

private theorem tileLeftInverse_0 : TileInterval tileLeftInverse 0 12 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_12 : TileInterval tileLeftInverse 12 24 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_24 : TileInterval tileLeftInverse 24 36 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_36 : TileInterval tileLeftInverse 36 48 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_48 : TileInterval tileLeftInverse 48 60 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_60 : TileInterval tileLeftInverse 60 72 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_72 : TileInterval tileLeftInverse 72 84 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_84 : TileInterval tileLeftInverse 84 96 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_96 : TileInterval tileLeftInverse 96 108 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_108 : TileInterval tileLeftInverse 108 120 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_120 : TileInterval tileLeftInverse 120 132 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_132 : TileInterval tileLeftInverse 132 144 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_144 : TileInterval tileLeftInverse 144 156 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_156 : TileInterval tileLeftInverse 156 168 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_168 : TileInterval tileLeftInverse 168 180 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_180 : TileInterval tileLeftInverse 180 192 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_192 : TileInterval tileLeftInverse 192 204 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_204 : TileInterval tileLeftInverse 204 216 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverse_216 : TileInterval tileLeftInverse 216 225 := by
  apply tileCheck
  unfold tileLeftInverse
  decide +kernel

private theorem tileLeftInverseAll : ∀ i, tileLeftInverse i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin tileLeftInverse_0
    tileLeftInverse_12)
    (tileJoin tileLeftInverse_24
    tileLeftInverse_36))
    (tileJoin (tileJoin tileLeftInverse_48
    tileLeftInverse_60)
    (tileJoin tileLeftInverse_72
    (tileJoin tileLeftInverse_84
    tileLeftInverse_96))))
    (tileJoin (tileJoin (tileJoin tileLeftInverse_108
    tileLeftInverse_120)
    (tileJoin tileLeftInverse_132
    (tileJoin tileLeftInverse_144
    tileLeftInverse_156)))
    (tileJoin (tileJoin tileLeftInverse_168
    tileLeftInverse_180)
    (tileJoin tileLeftInverse_192
    (tileJoin tileLeftInverse_204
    tileLeftInverse_216)))))

theorem axes_identify_cell : Function.Injective (fun i : Cell => (slot A i,slot B i)) :=
  by
    intro i j h
    have hi : tileIndex (slot A i,slot B i) = i.val := tileLeftInverseAll i
    have hj : tileIndex (slot A j,slot B j) = j.val := tileLeftInverseAll j
    exact Fin.ext (hi.symm.trans ((congrArg tileIndex h).trans hj))

theorem distinct_sites {p : Point ℝ} (h : Regular p) : Function.Injective (fun i => (p.eval (x i),p.eval (y i))) := by
  intro i j e; exact axes_identify_cell (Prod.ext (h.levels A (congrArg Prod.fst e)) (h.levels B (congrArg Prod.snd e)))

def fiber (b : Bool) (j : Slot (out b)) := (List.finRange 225).filter fun i => slot (out b) i = j

def tileTestsAt (b : Bool) (j : Slot (out b)) :=
  match fiber b j with
  | u::v::rest => rest.map fun w => (b,u,v,w)
  | _ => []

def testsOn (b : Bool) := (List.finRange (out b).count).flatMap (tileTestsAt b)

private def tileTestsC : Array (List (Bool × Cell × Cell × Cell)) := #[
  [(false,0,25,77)],
  [(false,1,2,26),(false,1,2,27),(false,1,2,78),(false,1,2,79)],
  [(false,3,6,28),(false,3,6,31),(false,3,6,80),(false,3,6,83)],
  [(false,4,5,7),(false,4,5,8),(false,4,5,29),(false,4,5,30),(false,4,5,32),(false,4,5,33),(false,4,5,81),(false,4,5,82),(false,4,5,84),(false,4,5,85)],
  [(false,9,34,86),(false,9,34,103)],
  [(false,10,11,35),(false,10,11,36),(false,10,11,87),(false,10,11,88),(false,10,11,104),(false,10,11,105)],
  [(false,12,14,37),(false,12,14,40),(false,12,14,89),(false,12,14,91),(false,12,14,106),(false,12,14,109)],
  [(false,13,15,16),(false,13,15,38),(false,13,15,39),(false,13,15,41),(false,13,15,42),(false,13,15,90),(false,13,15,92),(false,13,15,93),(false,13,15,107),(false,13,15,108),(false,13,15,110),(false,13,15,111)],
  [(false,17,43,94),(false,17,43,112)],
  [(false,18,19,44),(false,18,19,45),(false,18,19,95),(false,18,19,96),(false,18,19,113),(false,18,19,114)],
  [(false,20,23,46),(false,20,23,49),(false,20,23,97),(false,20,23,100),(false,20,23,115),(false,20,23,118)],
  [(false,21,22,24),(false,21,22,47),(false,21,22,48),(false,21,22,50),(false,21,22,98),(false,21,22,99),(false,21,22,101),(false,21,22,102),(false,21,22,116),(false,21,22,117),(false,21,22,119),(false,21,22,120)],
  [],
  [(false,52,53,122),(false,52,53,123)],
  [(false,54,57,124),(false,54,57,127)],
  [(false,55,56,58),(false,55,56,59),(false,55,56,125),(false,55,56,126),(false,55,56,128),(false,55,56,129)],
  [],
  [(false,61,62,131),(false,61,62,132)],
  [(false,63,66,133),(false,63,66,136)],
  [(false,64,65,67),(false,64,65,68),(false,64,65,134),(false,64,65,135),(false,64,65,137),(false,64,65,138)],
  [],
  [(false,70,71,140),(false,70,71,141)],
  [(false,72,75,142),(false,72,75,145)],
  [(false,73,74,76),(false,73,74,143),(false,73,74,144),(false,73,74,146),(false,73,74,147)],
  [],
  [(false,149,150,175),(false,149,150,176)],
  [(false,151,154,177),(false,151,154,180)],
  [(false,152,153,155),(false,152,153,156),(false,152,153,178),(false,152,153,179),(false,152,153,181),(false,152,153,182)],
  [],
  [(false,158,159,184),(false,158,159,185)],
  [(false,160,162,186),(false,160,162,189)],
  [(false,161,163,164),(false,161,163,187),(false,161,163,188),(false,161,163,190),(false,161,163,191)],
  [],
  [(false,166,167,193),(false,166,167,194)],
  [(false,168,171,195),(false,168,171,198)],
  [(false,169,170,172),(false,169,170,173),(false,169,170,196),(false,169,170,197),(false,169,170,199),(false,169,170,200)],
  [],
  [],
  [(false,204,205,207),(false,204,205,208)],
  [],
  [],
  [(false,212,213,215),(false,212,213,216)],
  [],
  [],
  [(false,220,221,223),(false,220,221,224)]]

private def tileTestsD : Array (List (Bool × Cell × Cell × Cell)) := #[
  [(true,0,51,148)],
  [(true,1,52,149),(true,1,52,201)],
  [(true,2,53,150),(true,2,53,202)],
  [(true,3,54,151),(true,3,54,203)],
  [(true,4,55,152),(true,4,55,204)],
  [(true,5,56,153),(true,5,56,205)],
  [(true,6,57,154),(true,6,57,206)],
  [(true,7,58,155),(true,7,58,207)],
  [(true,8,59,156),(true,8,59,208)],
  [(true,9,17,60),(true,9,17,69),(true,9,17,157),(true,9,17,165)],
  [(true,10,18,61),(true,10,18,70),(true,10,18,158),(true,10,18,166),(true,10,18,209),(true,10,18,217)],
  [(true,11,19,62),(true,11,19,71),(true,11,19,159),(true,11,19,167),(true,11,19,210),(true,11,19,218)],
  [(true,12,20,63),(true,12,20,72),(true,12,20,160),(true,12,20,168),(true,12,20,211),(true,12,20,219)],
  [(true,13,22,65),(true,13,22,74),(true,13,22,161),(true,13,22,170),(true,13,22,213),(true,13,22,221)],
  [(true,14,23,66),(true,14,23,75),(true,14,23,162),(true,14,23,171),(true,14,23,214),(true,14,23,222)],
  [(true,15,24,67),(true,15,24,76),(true,15,24,163),(true,15,24,172),(true,15,24,215),(true,15,24,223)],
  [(true,16,68,164),(true,16,68,173),(true,16,68,216),(true,16,68,224)],
  [(true,21,64,73),(true,21,64,169),(true,21,64,212),(true,21,64,220)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(true,34,43,183),(true,34,43,192)],
  [(true,35,44,184),(true,35,44,193)],
  [(true,36,45,185),(true,36,45,194)],
  [(true,37,46,186),(true,37,46,195)],
  [(true,38,47,187),(true,38,47,196)],
  [(true,39,48,188),(true,39,48,197)],
  [(true,40,49,189),(true,40,49,198)],
  [(true,41,50,190),(true,41,50,199)],
  [(true,42,191,200)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(true,86,94,130),(true,86,94,139)],
  [(true,87,95,131),(true,87,95,140)],
  [(true,88,96,132),(true,88,96,141)],
  [(true,89,97,133),(true,89,97,142)],
  [(true,90,99,135),(true,90,99,144)],
  [(true,91,100,136),(true,91,100,145)],
  [(true,92,101,137),(true,92,101,146)],
  [(true,93,102,138),(true,93,102,147)],
  [(true,98,134,143)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

private def tileBucket (b : Bool) (j : Slot (out b)) :=
  ((if b then tileTestsD else tileTestsC)[j.val]?).getD []

private def tileFiberfalse (i : Fin 45) : Prop :=
  tileTestsAt false i = tileBucket false i

private theorem tileFiberfalse_0 : TileInterval tileFiberfalse 0 2 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_2 : TileInterval tileFiberfalse 2 4 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_4 : TileInterval tileFiberfalse 4 6 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_6 : TileInterval tileFiberfalse 6 8 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_8 : TileInterval tileFiberfalse 8 10 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_10 : TileInterval tileFiberfalse 10 12 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_12 : TileInterval tileFiberfalse 12 14 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_14 : TileInterval tileFiberfalse 14 16 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_16 : TileInterval tileFiberfalse 16 18 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_18 : TileInterval tileFiberfalse 18 20 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_20 : TileInterval tileFiberfalse 20 22 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_22 : TileInterval tileFiberfalse 22 24 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_24 : TileInterval tileFiberfalse 24 26 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_26 : TileInterval tileFiberfalse 26 28 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_28 : TileInterval tileFiberfalse 28 30 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_30 : TileInterval tileFiberfalse 30 32 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_32 : TileInterval tileFiberfalse 32 34 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_34 : TileInterval tileFiberfalse 34 36 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_36 : TileInterval tileFiberfalse 36 38 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_38 : TileInterval tileFiberfalse 38 40 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_40 : TileInterval tileFiberfalse 40 42 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_42 : TileInterval tileFiberfalse 42 44 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalse_44 : TileInterval tileFiberfalse 44 45 := by
  apply tileCheck
  unfold tileFiberfalse
  decide +kernel

private theorem tileFiberfalseAll : ∀ i, tileFiberfalse i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin tileFiberfalse_0
    tileFiberfalse_2)
    (tileJoin tileFiberfalse_4
    (tileJoin tileFiberfalse_6
    tileFiberfalse_8)))
    (tileJoin (tileJoin tileFiberfalse_10
    (tileJoin tileFiberfalse_12
    tileFiberfalse_14))
    (tileJoin tileFiberfalse_16
    (tileJoin tileFiberfalse_18
    tileFiberfalse_20))))
    (tileJoin (tileJoin (tileJoin tileFiberfalse_22
    (tileJoin tileFiberfalse_24
    tileFiberfalse_26))
    (tileJoin tileFiberfalse_28
    (tileJoin tileFiberfalse_30
    tileFiberfalse_32)))
    (tileJoin (tileJoin tileFiberfalse_34
    (tileJoin tileFiberfalse_36
    tileFiberfalse_38))
    (tileJoin tileFiberfalse_40
    (tileJoin tileFiberfalse_42
    tileFiberfalse_44)))))

private def tileFibertrue (i : Fin 63) : Prop :=
  tileTestsAt true i = tileBucket true i

private theorem tileFibertrue_0 : TileInterval tileFibertrue 0 2 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_2 : TileInterval tileFibertrue 2 4 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_4 : TileInterval tileFibertrue 4 6 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_6 : TileInterval tileFibertrue 6 8 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_8 : TileInterval tileFibertrue 8 10 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_10 : TileInterval tileFibertrue 10 12 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_12 : TileInterval tileFibertrue 12 14 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_14 : TileInterval tileFibertrue 14 16 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_16 : TileInterval tileFibertrue 16 18 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_18 : TileInterval tileFibertrue 18 20 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_20 : TileInterval tileFibertrue 20 22 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_22 : TileInterval tileFibertrue 22 24 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_24 : TileInterval tileFibertrue 24 26 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_26 : TileInterval tileFibertrue 26 28 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_28 : TileInterval tileFibertrue 28 30 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_30 : TileInterval tileFibertrue 30 32 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_32 : TileInterval tileFibertrue 32 34 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_34 : TileInterval tileFibertrue 34 36 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_36 : TileInterval tileFibertrue 36 38 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_38 : TileInterval tileFibertrue 38 40 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_40 : TileInterval tileFibertrue 40 42 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_42 : TileInterval tileFibertrue 42 44 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_44 : TileInterval tileFibertrue 44 46 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_46 : TileInterval tileFibertrue 46 48 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_48 : TileInterval tileFibertrue 48 50 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_50 : TileInterval tileFibertrue 50 52 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_52 : TileInterval tileFibertrue 52 54 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_54 : TileInterval tileFibertrue 54 56 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_56 : TileInterval tileFibertrue 56 58 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_58 : TileInterval tileFibertrue 58 60 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_60 : TileInterval tileFibertrue 60 62 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrue_62 : TileInterval tileFibertrue 62 63 := by
  apply tileCheck
  unfold tileFibertrue
  decide +kernel

private theorem tileFibertrueAll : ∀ i, tileFibertrue i :=
  tileAll (tileJoin (tileJoin (tileJoin (tileJoin (tileJoin tileFibertrue_0
    tileFibertrue_2)
    (tileJoin tileFibertrue_4
    tileFibertrue_6))
    (tileJoin (tileJoin tileFibertrue_8
    tileFibertrue_10)
    (tileJoin tileFibertrue_12
    tileFibertrue_14)))
    (tileJoin (tileJoin (tileJoin tileFibertrue_16
    tileFibertrue_18)
    (tileJoin tileFibertrue_20
    tileFibertrue_22))
    (tileJoin (tileJoin tileFibertrue_24
    tileFibertrue_26)
    (tileJoin tileFibertrue_28
    tileFibertrue_30))))
    (tileJoin (tileJoin (tileJoin (tileJoin tileFibertrue_32
    tileFibertrue_34)
    (tileJoin tileFibertrue_36
    tileFibertrue_38))
    (tileJoin (tileJoin tileFibertrue_40
    tileFibertrue_42)
    (tileJoin tileFibertrue_44
    tileFibertrue_46)))
    (tileJoin (tileJoin (tileJoin tileFibertrue_48
    tileFibertrue_50)
    (tileJoin tileFibertrue_52
    tileFibertrue_54))
    (tileJoin (tileJoin tileFibertrue_56
    tileFibertrue_58)
    (tileJoin tileFibertrue_60
    tileFibertrue_62)))))

theorem exact_triples : List.ofFn triple = testsOn false ++ testsOn true := by
  have hc : tileTestsAt false = tileBucket false := funext tileFiberfalseAll
  have hd : tileTestsAt true = tileBucket true := funext tileFibertrueAll
  unfold testsOn
  rw [hc, hd]
  decide +kernel

end E101.Terminal.Pivot
