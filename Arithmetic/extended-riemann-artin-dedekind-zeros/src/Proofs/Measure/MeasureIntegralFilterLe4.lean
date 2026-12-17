module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Measure.MeasureTendstoEventuallyDefs5
import Proofs.Measure.MeasureFilterEnnrealEq8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
open aux_sym_10020
theorem aux_le_lem_735 (x : aux_sym_6440 L) (S T : L) :
    aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 T) x ≤ aux_sym_6129 (aux_sym_294 (S ⊔ T)) x + aux_sym_6129 (aux_sym_294 (S ⊓ T)) x :=
  AuxNs820.aux_le_lem_735 x S T
theorem aux_eq_lem_15238 (z x : aux_sym_6440 L) : aux_sym_6129 z x = integralDef_6 (fun S => aux_sym_6129 (aux_sym_294 S) x) z :=
  AuxNs820.aux_eq_lem_15238 z x
theorem aux_eq_lem_4633 (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 ⊤) x = x.aux_sym_181 := AuxNs820.aux_eq_lem_4633 x
theorem aux_le_lem_3639 (S T : L) (x : aux_sym_6440 L) :
    |aux_sym_6129 (aux_sym_294 S) x - aux_sym_6129 (aux_sym_294 T) x| ≤ aux_sym_2804 x * √(AuxStruct315.aux_decl_247 S T) :=
  AuxNs820.aux_le_lem_3639 S T x
theorem aux_le_lem_855 (S : L) {x y : aux_sym_6440 L} (h : x ≤ y) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_6129 (aux_sym_294 S) y :=
  AuxNs820.aux_le_lem_855 S h
theorem aux_le_lem_1525 {x y : aux_sym_6440 L} (h : x ≤ y) : x.aux_sym_181 ≤ y.aux_sym_181 := by
  rw [← aux_eq_lem_4633, ← aux_eq_lem_4633]
  exact aux_le_lem_855 ⊤ h
theorem aux_eq_lem_3528 {x y : aux_sym_6440 L} (h : x ≤ y) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y :=
  AuxNs820.aux_eq_lem_3528 h hm
theorem aux_le_lem_4153 (x : aux_sym_6440 L) (a : ℝ) (S : L) :
    aux_sym_6129 (aux_sym_294 S) x - a * val S ≤ aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ∧
    (aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ≤ aux_sym_6129 (aux_sym_294 S) x - a * val S → S ≤ x.step a) :=
  AuxNs820.aux_le_lem_4153 x a S

theorem aux_sym_9799.symm {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') : aux_sym_9799 x' x :=
  show x' ⊞₂ x = 0 from (aux_sym_7494 x' x).trans h
theorem aux_sym_9799.smul {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (a : ℝ≥0) : aux_sym_9799 (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from aux_lem_20007 h a
theorem aux_sym_9799.aux_decl_3 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') : x'.aux_decl_3 = x.aux_decl_3.map Neg.neg :=
  AuxNs820.aux_eq_lem_16570 h
theorem aux_sym_9799.aux_sym_181 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') : x'.aux_sym_181 = -x.aux_sym_181 := AuxNs820.aux_eq_lem_3383 h
theorem aux_sym_9799.aux_lem_330 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := AuxNs820.aux_lem_10401 h ha
theorem aux_sym_9799.i_sup_mem_lem_5 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := AuxNs820.i_sup_mem_lem_3 h a
theorem aux_lem_25392 {x x' : aux_sym_6440 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : aux_sym_9799 x x' := AuxNs820.aux_lem_25392 hD h
theorem aux_sym_9799.comp {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ)
    (hφ' : AuxNs1460 fun a => -φ (-a)) :
    aux_sym_9799 (comp φ hφ x) (comp _ hφ' x') := AuxNs820.aux_lem_15066 h φ hφ hφ'
theorem aux_sym_9799.aux_le_lem_6218 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (z : aux_sym_6440 L) : aux_sym_6129 z x + aux_sym_6129 z x' ≤ 0 :=
  aux_le_lem_7342 h z
theorem aux_sym_9799.aux_sym_6701 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (z : aux_sym_6440 L) :
    AuxNs5301 x x' z ↔ aux_sym_6129 z x + aux_sym_6129 z x' = 0 :=
  AuxNs820.aux_sym_6701 h z
theorem aux_sym_9799.aux_iff_lem_232 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') {z : aux_sym_6440 L} : AuxNs5301 x x' z ↔ aux_sym_5591 x x' z :=
  h.aux_sym_6701 z
theorem aux_sym_9799.aux_iff_lem_110 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (S : L) : AuxNs6352 x x' S ↔
    ∀ a, x.aux_decl_3 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := AuxNs820.aux_iff_lem_110 h S
theorem AuxNs6352.symm {x x' : aux_sym_6440 L} {S : L} (h : AuxNs6352 x x' S) : AuxNs6352 x' x S :=
  show aux_sym_6129 (aux_sym_294 S) x' + aux_sym_6129 (aux_sym_294 S) x = 0 from (add_comm _ _).trans h
theorem AuxNs5301.symm {x x' z : aux_sym_6440 L} (h : AuxNs5301 x x' z) : AuxNs5301 x' x z := fun a => (h a).symm
theorem aux_sym_9799.aux_subset_lem_98 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') : AuxNs6352 x x' ⊥ ∧ AuxNs6352 x x' ⊤ ∧
    SupClosed {S | AuxNs6352 x x' S} ∧ InfClosed {S | AuxNs6352 x x' S} ∧
    AuxStruct315.aux_decl_224 {S | AuxNs6352 x x' S} ⊆ {S | AuxNs6352 x x' S} := AuxNs820.aux_subset_lem_98 h
theorem aux_sym_9799.aux_lem_24368 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ)
    (hφ' : AuxNs1460 fun a => -φ (-a)) {S : L} (hS : AuxNs6352 x x' S) :
    AuxNs6352 (aux_sym_6440.comp φ hφ x) (aux_sym_6440.comp _ hφ' x') S :=
  AuxNs820.aux_lem_24368 h φ hφ hφ' hS
section Shift
variable {n n' x y z : aux_sym_6440 L} (h : aux_sym_9799 n n')
include h
theorem aux_sym_9799.aux_sym_5519 : AuxNs5301 n n' n := h.aux_iff_lem_232.2 (aux_lem_7677 h)
theorem aux_sym_9799.aux_lem_6816 : AuxNs5301 n n' n' := h.aux_iff_lem_232.2 (aux_lem_7677 h.symm).symm
theorem aux_sym_9799.aux_lem_30355 (c : ℝ) : AuxNs5301 n n' (const c) := by
  refine (h.aux_sym_6701 _).2 ?_
  rw [aux_eq_lem_2372, aux_eq_lem_2372, h.aux_sym_181]
  ring
theorem aux_sym_9799.aux_sym_5039 (hx : AuxNs5301 n n' x) (a : ℝ≥0) : AuxNs5301 n n' (a • x) :=
  h.aux_iff_lem_232.2 ((h.aux_iff_lem_232.1 hx).smul a)
theorem aux_sym_9799.aux_lem_29127 (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) : AuxNs5301 n n' (x ⊞₂ y) :=
  h.aux_iff_lem_232.2 ((h.aux_iff_lem_232.1 hx).box h (h.aux_iff_lem_232.1 hy))
theorem aux_sym_9799.aux_lem_22179 : AuxNs355.AuxNs2133 {z | AuxNs5301 n n' z} := by
  rw [show {z | AuxNs5301 n n' z} = {z | aux_sym_5591 n n' z} from Set.ext fun _ => h.aux_iff_lem_232]
  exact aux_lem_3139 h
theorem aux_sym_9799.of_nnreal_lem_149 (hx : AuxNs5301 n n' x) (a : ℝ≥0) : AuxNs5301 (a • n) (a • n') x :=
  (h.smul a).aux_iff_lem_232.2 ((h.aux_iff_lem_232.1 hx).aux_lem_238 a)
theorem aux_sym_9799.aux_eq_lem_8972 (hx : AuxNs5301 n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.aux_iff_lem_232.1 hx).aux_lem_114 h
theorem aux_sym_9799.aux_eq_lem_12972 (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) : aux_sym_6129 n (x ⊞₂ y) = aux_sym_6129 n x + aux_sym_6129 n y :=
  (h.aux_iff_lem_232.1 hx).aux_eq_lem_12972 h (h.aux_iff_lem_232.1 hy)
theorem aux_sym_9799.aux_lem_27896 (hx : AuxNs5301 n n' x) (hz : AuxNs5301 n n' z) : aux_sym_6129 z (x ⊞₂ n) = aux_sym_6129 z x + aux_sym_6129 z n :=
  (h.aux_iff_lem_232.1 hx).aux_lem_27896 h (h.aux_iff_lem_232.1 hz)
theorem aux_sym_9799.dist_lem_19 (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.aux_iff_lem_232.1 hx).dist_lem_19 h (h.aux_iff_lem_232.1 hy)
theorem aux_sym_9799.aux_eq_lem_3409 (hx : AuxNs5301 n n' x) (hy : AuxNs5301 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.aux_iff_lem_232.1 hx).aux_lem_58 h (h.aux_iff_lem_232.1 hy)
end Shift
theorem aux_sym_9799.aux_lem_114 {x x' z z' : aux_sym_6440 L} (h : aux_sym_9799 x x') (hz : AuxNs5301 x x' z) (hz' : AuxNs5301 x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.aux_eq_lem_8972 hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.aux_eq_lem_8972 hz'

section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem aux_le_lem_396 (x y : aux_sym_6440 L) :
    aux_sym_6129 x y ≤ aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ∧ aux_sym_2804 (aux_decl_211 f aux_sym_6589 ht x) = aux_sym_2804 x :=
  AuxNs820.aux_le_lem_396 f aux_sym_6589 ht x y
theorem eq_of_nnreal_lem_495 (t : ℝ≥0) (x : aux_sym_6440 L) : aux_decl_211 f aux_sym_6589 ht (t • x) = t • aux_decl_211 f aux_sym_6589 ht x := by
  rw [aux_eq_lem_22, aux_eq_lem_22, eq_of_nnreal_lem_102]
theorem aux_eq_zero_lem_473 : aux_decl_211 f aux_sym_6589 ht 0 = 0 := by
  simp only [aux_eq_lem_274, aux_eq_lem_8661]
theorem aux_lem_22837 : LipschitzWith 1 (aux_decl_211 f aux_sym_6589 ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := aux_le_lem_396 f aux_sym_6589 ht x y
  have hy := (aux_le_lem_396 f aux_sym_6589 ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [dist_lem, dist_lem, hx, hy]
  linarith
theorem dist_eq_lem_48 {x y : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 x y) :
    dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = dist x y := by
  have hx := (aux_le_lem_396 f aux_sym_6589 ht x y).2
  have hy := (aux_le_lem_396 f aux_sym_6589 ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_lem, dist_lem, hx, hy, h]
theorem eq_of_dist_lem_11 {x y : aux_sym_6440 L}
    (h : dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = dist x y) :
    aux_decl_211 f aux_sym_6589 ht (x ⊞₂ y) = aux_decl_211 f aux_sym_6589 ht x ⊞₂ aux_decl_211 f aux_sym_6589 ht y :=
  eq_of_dist_nnreal_lem_2 (aux_lem_22837 f aux_sym_6589 ht) (eq_of_nnreal_lem_495 f aux_sym_6589 ht) h
theorem aux_eq_lem_12610 (x y : aux_sym_6440 L) (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 x y) :
    aux_decl_211 f aux_sym_6589 ht (x ⊞₂ y) = aux_decl_211 f aux_sym_6589 ht x ⊞₂ aux_decl_211 f aux_sym_6589 ht y :=
  eq_of_dist_lem_11 f aux_sym_6589 ht (dist_eq_lem_48 f aux_sym_6589 ht h)
theorem aux_eq_lem_3696 {x y : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 x y) :
    aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y :=
  AuxNs820.aux_eq_lem_3696 f aux_sym_6589 ht h
theorem aux_sym_9799.aux_decl_211 {x x' : aux_sym_6440 L} (h : aux_sym_9799 x x')
    (e : dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht x') = dist x x') :
    aux_sym_9799 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht x') := by
  show aux_sym_6440.aux_decl_211 f aux_sym_6589 ht x ⊞₂ aux_sym_6440.aux_decl_211 f aux_sym_6589 ht x' = 0
  rw [← eq_of_dist_lem_11 f aux_sym_6589 ht e, show x ⊞₂ x' = 0 from h, aux_eq_zero_lem_473]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem aux_lem_12860 : Isometry (aux_decl_211 f aux_sym_6589 ht) :=
  Isometry.of_dist_eq fun x y => dist_eq_lem_38 f aux_sym_6589 ht hi x y
theorem aux_eq_lem_433 (x y : aux_sym_6440 L) : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 x y :=
  aux_eq_lem_12199 (aux_lem_12860 f aux_sym_6589 ht hi) (aux_eq_zero_lem_473 f aux_sym_6589 ht) x y
theorem aux_eq_lem_8766 (x y : aux_sym_6440 L) : aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y :=
  aux_eq_lem_3696 f aux_sym_6589 ht (aux_eq_lem_433 f aux_sym_6589 ht hi x y).le
theorem aux_eq_lem_7921 (x y : aux_sym_6440 L) :
    aux_decl_211 f aux_sym_6589 ht (x ⊞₂ y) = aux_decl_211 f aux_sym_6589 ht x ⊞₂ aux_decl_211 f aux_sym_6589 ht y :=
  eq_of_dist_lem_11 f aux_sym_6589 ht (dist_eq_lem_38 f aux_sym_6589 ht hi x y)
theorem aux_eq_lem_11077 : Set.range (aux_decl_211 f aux_sym_6589 ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  AuxNs820.aux_eq_lem_11077 f aux_sym_6589 ht hi
end h_step_31265
theorem dist_le_lem_85 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C : ℝ) (aux_sym_6589 ht hb) (x y : aux_sym_6440 L) :
    dist (auxDef_2180 f C aux_sym_6589 ht hb x) (auxDef_2180 f C aux_sym_6589 ht hb y) ≤ √C * dist x y :=
  AuxNs820.dist_le_lem_85 f C aux_sym_6589 ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem aux_lem_28523 (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (aux_sym_81 b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (dist_le_lem_85 (auxDef_3954 b a) 1 (aux_le_lem_437 b a) _ _ x y).trans (by simp)
theorem aux_eq_lem_6573 (b a : L) [Fact (b ≤ a)] (x : aux_sym_6440 L) :
    (aux_sym_81 b a x).aux_sym_181 = aux_sym_6129 (aux_sym_294 a) x - aux_sym_6129 (aux_sym_294 b) x :=
  AuxNs820.aux_eq_lem_6573 x
theorem integral_le_lem_15 {x y : aux_sym_6440 L} (h : ∀ a, 0 ≤ aux_sym_6129 (aux_sym_294 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.aux_decl_3 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).aux_decl_3 :=
  AuxNs820.integral_le_lem_15 h c
end aux_sym_6440

end aux_sym_4249
