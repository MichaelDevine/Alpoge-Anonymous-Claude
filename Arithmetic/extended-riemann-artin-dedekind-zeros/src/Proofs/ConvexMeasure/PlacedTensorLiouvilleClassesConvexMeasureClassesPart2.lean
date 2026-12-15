module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure942Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs3666

namespace ConvexMeasureNs826
section Classes
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def ConvexMeasureClassesNs2 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem convex_measure_eq_zero_lem_504 (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_2218, FilteredRingGrading.convex_measure_eq_lem_136]

theorem ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 (c : CoreArithmeticNs170.Closed2 𝒲) : ConvexMeasureClassesNs2 𝒲 0 := fun a => by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  exacts [c.core_arithmetic_eq_of_zmod_lem Unit, c.bot Unit]
theorem ConvexMeasureClassesNs2.smul (c : CoreArithmeticNs170.Closed2 𝒲) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) (t : ℝ≥0) : ConvexMeasureClassesNs2 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [convex_measure_eq_zero_lem_504]
    exact ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 c
  · intro a
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht]
    exact hy _
theorem ConvexMeasureClassesNs2.mvpolyPolyDef_12 (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) :
    ConvexMeasureClassesNs2 (C.IsAbsExistsPred140 𝒲) (C.mvpolyPolyDef_12 c y) :=
  fun a => ⟨_, fun _ => hy _, C.convex_measure_eq_lem_6572 c y a⟩
theorem ConvexMeasureClassesNs2.convex_measure_eq_lem_2172 (C : M.ConvexMeasureClassesNs) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) : ConvexMeasureClassesNs2 (C.IsAbsExistsPred216 𝒲) (C.convex_measure_eq_lem_2172 y) :=
  fun a => ⟨_, hy a, C.convex_measure_eq_lem_2100 y a⟩

def ConvexMeasureClassesNs.CoreArithmeticNs3258 (C : M.ConvexMeasureClassesNs) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem ConvexMeasureClassesNs.CoreArithmeticNs3258.convex_measure_mem_lem_12 {C : M.ConvexMeasureClassesNs} {z : M.F} (hC : C.CoreArithmeticNs3258 z) (c : CoreArithmeticNs170.Closed2 𝒲) (hz : ConvexMeasureClassesNs2 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.core_arithmetic_eq_of_zmod_lem Unit, c.bot Unit, hz a]
theorem convex_measure_exists_lem_144 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ), C.CoreArithmeticNs3258 T ∧ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := convex_measure_exists_lem_216 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | h_lt_hyp_82
  · rw [e, convex_measure_eq_zero_lem_504, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82]⟩)

variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem Indep.convex_measure_eq_lem_1594 {x y z : M.F} (hx : ConvexMeasureClassesNs2 𝒲 x) (hy : ConvexMeasureClassesNs2 𝒲 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine FilteredRingGrading.convex_measure_eq_lem_4038 fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.matrix_linear_eq_lem_11540 c c' hb ih.1 (hz t)
    simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.ConvexMeasureClassesNs} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_1746 (l : Fin C.n → ℝ) {y z : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    C.mvpolyPolyDef_12 l (y ⊞₂ z) = C.mvpolyPolyDef_12 l y ⊞₂ C.convex_measure_eq_lem_2172 z := by
  have e := C.convex_measure_eq_lem_528 l 0 fun j a b => ConvexMeasureClassesNs.matrix_linear_le_lem_1380 h c c' hC j (hy a) (hz b)
  rw [add_zero, ConvexMeasureClassesNs.convex_measure_le_lem_3750] at e
  exact e.symm
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_6684 {y z : M.F} (hy : ConvexMeasureClassesNs2 h_step_hyp_38994 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    C.convex_measure_eq_lem_2172 (y ⊞₂ z) = C.convex_measure_eq_lem_2172 y ⊞₂ C.convex_measure_eq_lem_2172 z := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) ?_).symm
  · rw [ConvexMeasureClassesNs.convex_measure_eq_lem_2100, ConvexMeasureClassesNs.convex_measure_eq_lem_2100, ConvexMeasureClassesNs.convex_measure_eq_lem_2100,
      ← ConvexMeasureClassesNs.matrix_linear_eq_lem_3234 h c c' hC (hy a) (hz b)]
    exact (C.convexMeasureDef_832 Unit).mono (FilteredRingGrading.convex_measure_le_lem_2472 y z a b)
  · rw [ConvexMeasureClassesNs.convex_measure_eq_lem_7460, ConvexMeasureClassesNs.convex_measure_eq_lem_7460, ConvexMeasureClassesNs.convex_measure_eq_lem_7460, FilteredRingGrading.convex_measure_eq_lem_1062]
end Classes

section Degree
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) (l : Fin C.n → ℝ)
include hm

theorem ConvexMeasureClassesNs.abs_le_lem_1184 {V : M.F} (hV : V.integrable_integral_eq_of_tendsto_lem = 0) : |C.artinGaloisDef_40 l| ≤ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 l V) := by
  have e := FilteredRingGrading.abs_le_lem_1098 (L := C.matrixLinearDef_1292.Sub Unit) (C.matrix_linear_eq_lem_6294.trans hm) (C.mvpolyPolyDef_12 l V)
  rwa [C.convex_measure_eq_lem_1950, hV, zero_sub, abs_neg] at e

include core_arithmetic_eq_lem_15176
theorem ConvexMeasureClassesNs.card_eq_lem_500 (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β = diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β - Fintype.card ρ * C.artinGaloisDef_40 l := by
  have hg : C.matrixLinearDef_1292.mass_2 = 1 := C.matrix_linear_eq_lem_6294.trans hm
  have e₁ : ∀ i, C.mvpolyPolyDef_12 l 0 ⊞₂ C.convex_measure_eq_lem_2172 (y i) = C.mvpolyPolyDef_12 l (y i) := fun i => by
    rw [← C.convex_measure_le_lem_3750, C.convex_measure_le_lem_3388, add_zero]
  have e₂ : ∀ i, C.mvpolyPolyDef_12 (-l) 0 ⊞₂ C.mvpolyPolyDef_12 l (y i) = C.convex_measure_eq_lem_2172 (y i) := fun i => by
    rw [C.convex_measure_le_lem_3388, neg_add_cancel, C.convex_measure_le_lem_3750]
  have m₁ : (C.mvpolyPolyDef_12 l 0).integrable_integral_eq_of_tendsto_lem = -C.artinGaloisDef_40 l := by rw [C.convex_measure_eq_lem_1950, FilteredRingGrading.convex_measure_eq_zero_lem_854, zero_sub]
  have m₂ : (C.mvpolyPolyDef_12 (-l) 0).integrable_integral_eq_of_tendsto_lem = C.artinGaloisDef_40 l := by
    rw [C.convex_measure_eq_lem_1950, FilteredRingGrading.convex_measure_eq_zero_lem_854, zero_sub, ConvexMeasureClassesNs.artinGaloisDef_40, ConvexMeasureClassesNs.artinGaloisDef_40]
    simp [Finset.sum_neg_distrib]
  have u₁ := card_le_lem_308 hg core_arithmetic_eq_lem_15176 (C.mvpolyPolyDef_12 l 0) (fun i => C.convex_measure_eq_lem_2172 (y i)) β
  have tensorLiouvilleDef_56 := card_le_lem_308 hg core_arithmetic_eq_lem_15176 (C.mvpolyPolyDef_12 (-l) 0) (fun i => C.mvpolyPolyDef_12 l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ tensorLiouvilleDef_56
  linarith

variable {η : ℝ} (hη : |C.artinGaloisDef_40 l| ≤ η)
include hη
theorem ConvexMeasureClassesNs.card_le_lem_948 (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β ≤ diff_matrix_det_eq_lem v y β + Fintype.card ρ * η := by
  rw [ConvexMeasureClassesNs.card_eq_lem_500 hm core_arithmetic_eq_lem_15176 C l y β]
  have e₁ : diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β ≤ diff_matrix_det_eq_lem v y β := convex_measure_le_lem_3168 hm core_arithmetic_eq_lem_15176 C.core_arithmetic_le_of_poly_lem_2 y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem ConvexMeasureClassesNs.card_le_lem_1062 {T : M.F} (hT : T.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, T.schemes_curves_eq_lem_2 {a} = 0) (hC : C.CoreArithmeticNs3258 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ diff_matrix_det_eq_lem v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β := by
  have e₁ : L ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (convex_measure_le_lem_3364 hm core_arithmetic_eq_lem_15176 hT sum_le_lem_288 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [ConvexMeasureClassesNs.card_eq_lem_500 hm core_arithmetic_eq_lem_15176 C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure ConvexMeasureStruct66 (𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : ConvexMeasureNs826.{u} K
  mass : N.mass_2 = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  prop_fld_496 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : CoreArithmeticNs170.Closed2 𝒱
  closed' : CoreArithmeticNs170.Closed2 prop_fld_496
  indep : N.Indep 𝒱 prop_fld_496
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, ConvexMeasureClassesNs2 𝒲 y → ConvexMeasureClassesNs2 𝒱 (G y)
  steps' : ∀ y, ConvexMeasureClassesNs2 h_step_hyp_38994 y → ConvexMeasureClassesNs2 prop_fld_496 (G' y)
  small : norm_integral_eq_of_measurable_lem (G (ϱ • T)) ≤ η
  artin_galois_le_of_matrix_prime_lem : norm_integral_eq_of_measurable_lem (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, IsMatrixMatrixExistsPred18 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, ConvexMeasureClassesNs2 𝒲 (y i)) → (∀ i, ConvexMeasureClassesNs2 h_step_hyp_38994 (y' i)) →
      diff_matrix_det_eq_lem v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ diff_matrix_det_eq_lem v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, IsMatrixMatrixExistsPred18 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, ConvexMeasureClassesNs2 𝒲 (y i)) → (∀ i, ConvexMeasureClassesNs2 h_step_hyp_38994 (y' i)) →
      (∀ (σ : ℝ≥0) i, ConvexMeasureClassesNs2 h_step_hyp_38994 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ diff_matrix_det_eq_lem v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ diff_matrix_det_eq_lem v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem convex_measure_nonempty_lem_10 (hm : M.mass_2 = 1) (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994) {T T' : M.F}
    (hT : ConvexMeasureClassesNs2 𝒲 T) (hT' : ConvexMeasureClassesNs2 h_step_hyp_38994 T') (m₀ : T.integrable_integral_eq_of_tendsto_lem = 0) (m₀' : T'.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, T.schemes_curves_eq_lem_2 {a} = 0)
    (na' : ∀ a, T'.schemes_curves_eq_lem_2 {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (ConvexMeasureStruct66 𝒲 h_step_hyp_38994 T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := convex_measure_exists_lem_144 T ϱ hη
  have h_le_hyp_8244 := hC.convex_measure_mem_lem_12 c hT
  have hg : C.matrixLinearDef_1292.mass_2 = 1 := C.matrix_linear_eq_lem_6294.trans hm
  have cc := ConvexMeasureClassesNs.matrix_linear_prop_lem_2222 c h_le_hyp_8244
  have cg := ConvexMeasureClassesNs.matrix_linear_prop_lem_1836 h c c' h_le_hyp_8244
  have matrix_linear_eq_zero_lem_1390 : C.matrixLinearDef_1292.Indep (C.IsAbsExistsPred140 𝒲) (C.IsAbsExistsPred216 h_step_hyp_38994) := ConvexMeasureClassesNs.matrix_linear_mem_lem_2344 h c h_le_hyp_8244
  have hi : C.matrixLinearDef_1292.Indep (C.IsAbsExistsPred216 h_step_hyp_38994) (C.IsAbsExistsPred140 𝒲) := matrix_linear_eq_zero_lem_1390.symm
  have hl : |C.artinGaloisDef_40 l| ≤ η :=
    (ConvexMeasureClassesNs.abs_le_lem_1184 hm C l (by rw [FilteredRingGrading.integral_le_lem_12, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := convex_measure_exists_lem_144 (C.convex_measure_eq_lem_2172 T') ϱ hη
  have h_le_hyp_2874 := hD.convex_measure_mem_lem_12 cg (hT'.convex_measure_eq_lem_2172 C)
  have hl' : |D.artinGaloisDef_40 l'| ≤ η :=
    (ConvexMeasureClassesNs.abs_le_lem_1184 hg D l' (by rw [FilteredRingGrading.integral_le_lem_12, ConvexMeasureClassesNs.convex_measure_eq_lem_7460, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, ConvexMeasureClassesNs2 𝒲 y → ConvexMeasureClassesNs2 h_step_hyp_38994 y' →
      D.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l y) ⊞₂ D.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 y') = D.mvpolyPolyDef_12 l' (C.mvpolyPolyDef_12 l (y ⊞₂ y')) := fun hy hy' => by
    rw [ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' h_le_hyp_8244 l hy hy', convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l _),
      ConvexMeasureClassesNs.convex_measure_eq_lem_1746 hi cg cc h_le_hyp_2874 l' (hy'.convex_measure_eq_lem_2172 C) (hy.mvpolyPolyDef_12 C l), convex_measure_eq_lem_5090]
  have hj : D.matrixLinearDef_1292.Indep (D.IsAbsExistsPred140 (C.IsAbsExistsPred216 h_step_hyp_38994)) (D.IsAbsExistsPred216 (C.IsAbsExistsPred140 𝒲)) := ConvexMeasureClassesNs.matrix_linear_mem_lem_2344 hi cg h_le_hyp_2874
  refine ⟨⟨D.matrixLinearDef_1292, (ConvexMeasureClassesNs.matrix_linear_eq_lem_6294 D).trans hg, D.IsAbsExistsPred216 (C.IsAbsExistsPred140 𝒲), D.IsAbsExistsPred140 (C.IsAbsExistsPred216 h_step_hyp_38994),
    ConvexMeasureClassesNs.matrix_linear_prop_lem_1836 hi cg cc h_le_hyp_2874, ConvexMeasureClassesNs.matrix_linear_prop_lem_2222 cg h_le_hyp_2874, hj.symm,
    fun y => D.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l y), fun y => D.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 y), fun y hy => (hy.mvpolyPolyDef_12 C l).convex_measure_eq_lem_2172 D,
    fun y hy => (hy.convex_measure_eq_lem_2172 C).mvpolyPolyDef_12 D l', (ConvexMeasureClassesNs.convex_measure_le_lem_624 D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show norm_integral_eq_of_measurable_lem (D.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 (ϱ • T'))) ≤ η
    rwa [ConvexMeasureClassesNs.convex_measure_eq_lem_6198]
  · intro ρ κ _ _ _ v core_arithmetic_eq_lem_15176 y y' β hy hy'
    show diff_matrix_det_eq_lem v (fun i => D.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l (y i)) ⊞₂ D.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := ConvexMeasureClassesNs.card_le_lem_948 hg core_arithmetic_eq_lem_15176 D l' hl' (fun i => C.mvpolyPolyDef_12 l (y i ⊞₂ y' i)) β
    have e₂ := ConvexMeasureClassesNs.card_le_lem_948 hm core_arithmetic_eq_lem_15176 C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v core_arithmetic_eq_lem_15176 y y' β hy hy' hσ L hL
    show L - _ ≤ diff_matrix_det_eq_lem v (fun i => D.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l (y i)) ⊞₂ D.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        diff_matrix_det_eq_lem v (fun i => σ • C.convex_measure_eq_lem_2172 T' ⊞₂ C.mvpolyPolyDef_12 l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.convex_measure_eq_lem_2172 T' ⊞₂ C.mvpolyPolyDef_12 l (y i ⊞₂ y' i) = C.mvpolyPolyDef_12 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' h_le_hyp_8244 l (hy i) (hy' i),
          ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' h_le_hyp_8244 l (hy i) (hσ σ i),
          ConvexMeasureClassesNs.convex_measure_eq_lem_6684 h c c' h_le_hyp_8244 (hT'.smul c' σ) (hy' i), ConvexMeasureClassesNs.convex_measure_eq_lem_6198,
          convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l (y i)),
          ← hi.convex_measure_eq_lem_1594 cg cc ((hT'.convex_measure_eq_lem_2172 C).smul cg σ) ((hy' i).convex_measure_eq_lem_2172 C) ((hy i).mvpolyPolyDef_12 C l),
          convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l (y i))]
      simp only [hw]
      refine ConvexMeasureClassesNs.card_le_lem_1062 hm core_arithmetic_eq_lem_15176 C l hl m₀ sum_le_lem_288 hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.convex_measure_eq_lem_1594 c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := ConvexMeasureClassesNs.card_le_lem_1062 hg core_arithmetic_eq_lem_15176 D l' hl' (by rw [ConvexMeasureClassesNs.convex_measure_eq_lem_7460, m₀'])
      (fun a => by rw [ConvexMeasureClassesNs.convex_measure_eq_lem_1624, na']) hD (fun i => C.mvpolyPolyDef_12 l (y i ⊞₂ y' i)) β s₁
    linarith

end ConvexMeasureNs826
end PlacedTensorLiouville
