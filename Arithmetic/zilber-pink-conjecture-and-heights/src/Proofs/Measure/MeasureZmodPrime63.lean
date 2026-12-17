module

public import Proofs.Measure.MeasureAlgHomZmod5
public import Proofs.Measure.MeasureMatrixSubgroup8
import Proofs.Measure.MeasureLinIndepZmod
import Proofs.Measure.MeasureZmodPrime85

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {a₂ : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112
def aux_sym_3781 (x x' z : M.F) : ℝ := -(aux_sym_6129 z x + aux_sym_6129 z x')
structure AuxNs473 (X : AuxNs112 a) (ε : ℝ) where
  H : auxDef_270 p → M.F
  fld_2958 : ∀ (g : AuxNs6406 p) j, j ≠ 0 → a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (H j) = H (g.1 j)
  aux_sym_6056 : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).aux_decl_133 A) ≤ dist X.auxDef_10489 (X.auxDef_10489.aux_decl_133 A) + ε
  norm : |aux_sym_2804 (H (e p 0)) - aux_sym_2804 X.auxDef_10489| ≤ ε
  mean : |(H (e p 0)).aux_sym_181| ≤ ε
  aux_sym_4773 : ∀ i ≤ 2, aux_sym_3781 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  fld_227 : |aux_sym_6129 (H (e p 0)) (X.f 0) + aux_sym_6129 (H (e p 0)) (X.f 1) - (p + 1) * aux_sym_2804 (X.f 0) ^ 2| ≤ ε
  aux_sym_3472 : (p ^ 2 + p + 1) * (X.aux_sym_153 - p * aux_sym_2804 (X.f 0) ^ 2) ≤
    aux_sym_10836 (fun s => H (zmodDef_275 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace AuxNs473
variable {X : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := aux_decl_19 fun n => Φ.H (e p n)
def aux_sym_3452 : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := aux_sym_6129 Φ.H₀ (X.f 0) - (p + 1) * aux_sym_2804 (X.f 0) ^ 2 / 2
def AuxNs5286 (G : AuxNs112 a) (η : ℝ) : Prop := ∀ i ≤ 2, aux_sym_3781 (G.f i) (G.h i) Φ.H₀ ≤ η
def AuxNs11 (η : ℝ) (Z : M.F) : Prop :=
  X.auxDef_9106 0 Z → ∑ s, aux_sym_6129 (X.F (zmodDef_275 s)) Z - η * aux_sym_2804 Z ≤ aux_sym_6129 Φ.H₀ Z
def aux_sym_384 (η : ℝ) (Y : AuxNs112 a) : Prop :=
  X.auxDef_9106 0 (Y.f 0) → Y.aux_sym_153 ≤ X.aux_sym_153 + 2 * (p + 1) * aux_sym_6129 Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * aux_sym_2804 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + aux_sym_2804 (Y.f 0 ⊞₂ X.h 0)) ^ 2
def AuxNs99 (η : ℝ) : Prop :=
  ∀ (N : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) (n n' : N.F),
    aux_sym_6440.aux_sym_9799 n n' →
    (∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ (h Unit) x)) →
    ∑ s, aux_sym_6129 (aux_sym_3844.aux_decl_926 φ (h Unit) (X.F (zmodDef_275 s))) n - η * aux_sym_2804 n ≤
      aux_sym_6129 (aux_sym_3844.aux_decl_926 φ (h Unit) Φ.H₀) n
theorem aux_sym_8974 : AuxNs881 fun n => Φ.H (e p n) := fun i j =>
  ⟨a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 (primeDef_163 p i j)), aux_lem_22905 _ _, aux_sym_10195 _ _, fun n =>
    (Φ.fld_2958 _ _ (aux_ne_zero_lem_5 n)).trans (congrArg Φ.H (aux_eq_lem_8944 _ _ n))⟩
theorem aux_eq_lem_14750 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Φ.b = Φ.b := by
  refine Φ.aux_sym_8974.eq_of_eventually_filter_lem (aux_lem_22905 _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.fld_2958 _ _ (aux_ne_zero_lem_5 n), hn]
theorem aux_eq_lem_13446 (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Φ.aux_sym_3452 = Φ.aux_sym_3452 := by
  have hl : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (X.h 0) = X.h 0 :=
    (X.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg X.H (aux_eq_lem_12940 auxDef_5722 g (by simp)))
  change aux_sym_3844.aux_decl_926 _ _ (_ ⊞₂ _) = _
  rw [aux_sym_1736, aux_sym_10195]
  exact congrArg₂ (· ⊞₂ ·) (Φ.aux_eq_lem_14750 g) (congrArg _ hl)

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
open MeasureZmodNs104
include hM in
theorem aux_lem_12589 (i : AuxNs651 a a₂) :
    ∃ Φ' : AuxNs473 (X.aux_decl_668 i) ε, ∀ j, Φ'.H j = i.aux_sym_4638 (Φ.H j) := by
  refine ⟨⟨fun j => i.aux_sym_4638 (Φ.H j), fun g j hj => by rw [← i.aux_eq_lem_14431, Φ.fld_2958 g j hj],
    fun c j hc => congrArg i.aux_sym_4638 (Φ.aux_sym_6056 c j hc), fun A => ?_, ?_, ?_, fun k hk => ?_, ?_, ?_⟩,
    fun _ => rfl⟩
  · rw [aux_eq_lem_6171, dist_eq_of_nnreal_lem_4, dist_eq_of_nnreal_lem_4]; exact Φ.tail A
  · rw [aux_eq_lem_6171, aux_eq_lem_3315, aux_eq_lem_3315]; exact Φ.norm
  · rw [aux_eq_lem_8660]; exact Φ.mean
  · simpa only [aux_sym_3781, AuxNs112.f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, aux_eq_lem_3308] using Φ.aux_sym_4773 k hk
  · simpa only [AuxNs112.f, aux_eq_lem_16360, aux_eq_lem_3308, aux_eq_lem_3315] using Φ.fld_227
  · simpa only [aux_eq_lem_10104, AuxNs112.f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, aux_eq_lem_3315, ← aux_lem_5346, ← aux_eq_lem_2898,
      aux_eq_lem_5936] using Φ.aux_sym_3472
def map (i : AuxNs651 a a₂) : AuxNs473 (X.aux_decl_668 i) ε := (Φ.aux_lem_12589 hM i).choose
theorem aux_eq_lem_211 (i : AuxNs651 a a₂) (j) : (Φ.map hM i).H j = i.aux_sym_4638 (Φ.H j) :=
  (Φ.aux_lem_12589 hM i).choose_spec j
theorem aux_eq_lem_1964 (i : AuxNs651 a a₂) : (Φ.map hM i).b = i.aux_sym_4638 Φ.b := by
  simp only [AuxNs473.b, aux_eq_lem_211]
  exact (Φ.aux_sym_8974.aux_eq_lem_5912 (aux_lem_21014 i)).symm
theorem aux_eq_lem_14369 (i : AuxNs651 a a₂) : (Φ.map hM i).aux_sym_3452 = i.aux_sym_4638 Φ.aux_sym_3452 := by
  rw [AuxNs473.aux_sym_3452, AuxNs473.aux_sym_3452, aux_eq_lem_1964, aux_eq_lem_2898, aux_lem_5346]; rfl
theorem aux_eq_lem_947 (i : AuxNs651 a a₂) : (Φ.map hM i).sig = i.aux_sym_4638 Φ.sig := by
  rw [AuxNs473.sig, AuxNs473.sig, AuxNs473.H₀, AuxNs473.H₀, aux_eq_lem_211, aux_eq_lem_1391, aux_eq_lem_2898, aux_lem_5346]
theorem aux_lem_8495 (i : AuxNs651 a a₂) {G η} (h : Φ.AuxNs5286 G η) :
    (Φ.map hM i).AuxNs5286 (G.aux_decl_668 i) η := fun k hk => by
  simpa only [aux_sym_3781, AuxNs473.H₀, aux_eq_lem_211, AuxNs112.f, AuxNs112.h, aux_eq_lem_16360, aux_eq_lem_13074, aux_eq_lem_3308] using h k hk

end AuxNs473
def AuxNs473.aux_sym_8606 {X : AuxNs112 a₂} (Φ : AuxNs473 X 0) (i : AuxNs651 a a₂) : Prop :=
  (∀ Z, Φ.AuxNs11 0 (i.aux_sym_4638 Z)) ∧ ∀ Y : AuxNs112 a, Φ.aux_sym_384 0 (Y.aux_decl_668 i)

end aux_sym_4249.aux_sym_1256
