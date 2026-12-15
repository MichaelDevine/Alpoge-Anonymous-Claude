module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure942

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

theorem ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 (c : CoreArithmeticNs170.Closed2 𝒲) : ConvexMeasureClassesNs2 𝒲 0 := fun a => by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  exacts [c.core_arithmetic_eq_of_zmod_lem Unit, c.bot Unit]
theorem ConvexMeasureClassesNs2.smul (c : CoreArithmeticNs170.Closed2 𝒲) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) (t : ℝ≥0) : ConvexMeasureClassesNs2 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact ConvexMeasureClassesNs2.mvpoly_poly_eq_lem_20 c
  · exact fun a => FilteredRingGrading.convex_measure_eq_lem_7182 ht y a ▸ hy _
theorem ConvexMeasureClassesNs2.mvpolyPolyDef_12 (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) :
    ConvexMeasureClassesNs2 (C.IsAbsExistsPred140 𝒲) (C.mvpolyPolyDef_12 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem ConvexMeasureClassesNs2.convex_measure_eq_lem_2172 (C : M.ConvexMeasureClassesNs) {y : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) : ConvexMeasureClassesNs2 (C.IsAbsExistsPred216 𝒲) (C.convex_measure_eq_lem_2172 y) :=
  fun _ => ⟨_, hy _, rfl⟩

def ConvexMeasureClassesNs.CoreArithmeticNs3258 (C : M.ConvexMeasureClassesNs) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem ConvexMeasureClassesNs.CoreArithmeticNs3258.convex_measure_mem_lem_12 {C : M.ConvexMeasureClassesNs} {z : M.F} (hC : C.CoreArithmeticNs3258 z) (c : CoreArithmeticNs170.Closed2 𝒲) (hz : ConvexMeasureClassesNs2 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.core_arithmetic_eq_of_zmod_lem Unit, c.bot Unit, hz a]
theorem convex_measure_exists_lem_144 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.ConvexMeasureClassesNs) (c : Fin C.n → ℝ), C.CoreArithmeticNs3258 T ∧ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := convex_measure_exists_lem_216 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (FilteredRingGrading.convex_measure_eq_lem_7182 h T a)⟩)]

variable (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲) (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994)
include h c c'
theorem Indep.convex_measure_eq_lem_1594 {x y z : M.F} (hx : ConvexMeasureClassesNs2 𝒲 x) (hy : ConvexMeasureClassesNs2 𝒲 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine FilteredRingGrading.convex_measure_eq_lem_4038 fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.matrix_linear_eq_lem_11540 c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [matrix_mem_lem_262] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.ConvexMeasureClassesNs} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_1746 (l : Fin C.n → ℝ) {y z : M.F} (hy : ConvexMeasureClassesNs2 𝒲 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    C.mvpolyPolyDef_12 l (y ⊞₂ z) = C.mvpolyPolyDef_12 l y ⊞₂ C.convex_measure_eq_lem_2172 z := by
  rw [← C.convex_measure_le_lem_3750, C.convex_measure_eq_lem_528 l 0 fun j a b => ConvexMeasureClassesNs.matrix_linear_le_lem_1380 h c c' hC j (hy a) (hz b), add_zero]
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_6684 {y z : M.F} (hy : ConvexMeasureClassesNs2 h_step_hyp_38994 y) (hz : ConvexMeasureClassesNs2 h_step_hyp_38994 z) :
    C.convex_measure_eq_lem_2172 (y ⊞₂ z) = C.convex_measure_eq_lem_2172 y ⊞₂ C.convex_measure_eq_lem_2172 z := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) (by simp only [C.convex_measure_eq_lem_7460, FilteredRingGrading.convex_measure_eq_lem_1062, le_refl])).symm
  rw [C.convex_measure_eq_lem_2100, C.convex_measure_eq_lem_2100, C.convex_measure_eq_lem_2100, ← ConvexMeasureClassesNs.matrix_linear_eq_lem_3234 h c c' hC (hy a) (hz b)]
  exact (C.convexMeasureDef_832 Unit).monotone (FilteredRingGrading.convex_measure_le_lem_2472 y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) (l : Fin C.n → ℝ)
include hm

theorem ConvexMeasureClassesNs.abs_le_lem_1184 {V : M.F} (hV : V.integrable_integral_eq_of_tendsto_lem = 0) : |C.artinGaloisDef_40 l| ≤ norm_integral_eq_of_measurable_lem (C.mvpolyPolyDef_12 l V) := by
  have := FilteredRingGrading.abs_le_lem_1098 (L := C.matrixLinearDef_1292.Sub Unit) (C.matrix_linear_eq_lem_6294.trans hm) (C.mvpolyPolyDef_12 l V)
  rwa [C.convex_measure_eq_lem_1950, hV, zero_sub, abs_neg] at this

include core_arithmetic_eq_lem_15176
theorem ConvexMeasureClassesNs.card_eq_lem_500 (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β = diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β - Fintype.card ρ * C.artinGaloisDef_40 l := by
  have h₁ := card_le_lem_308 (C.matrix_linear_eq_lem_6294.trans hm) core_arithmetic_eq_lem_15176 (C.mvpolyPolyDef_12 l 0) (fun i => C.mvpolyPolyDef_12 0 (y i)) β
  have h₂ := card_le_lem_308 (C.matrix_linear_eq_lem_6294.trans hm) core_arithmetic_eq_lem_15176 (C.mvpolyPolyDef_12 (-l) 0) (fun i => C.mvpolyPolyDef_12 l (y i)) β
  have e : C.artinGaloisDef_40 (-l) = -C.artinGaloisDef_40 l := by simp [ConvexMeasureClassesNs.artinGaloisDef_40]
  simp only [C.convex_measure_le_lem_3388, add_zero, neg_add_cancel, C.convex_measure_eq_lem_1950, FilteredRingGrading.convex_measure_eq_zero_lem_854, e] at h₁ h₂
  simp only [C.convex_measure_le_lem_3750] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.artinGaloisDef_40 l| ≤ η)
include hη
theorem ConvexMeasureClassesNs.card_le_lem_948 (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β ≤ diff_matrix_det_eq_lem v y β + Fintype.card ρ * η := by
  have h₁ : diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β ≤ diff_matrix_det_eq_lem v y β := convex_measure_le_lem_3168 hm core_arithmetic_eq_lem_15176 C.matrixLinearDef_344 y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.card_eq_lem_500 hm core_arithmetic_eq_lem_15176]
  linarith
theorem ConvexMeasureClassesNs.card_le_lem_1062 {T : M.F} (hT : T.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, T.schemes_curves_eq_lem_2 {a} = 0) (hC : C.CoreArithmeticNs3258 T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ diff_matrix_det_eq_lem v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ diff_matrix_det_eq_lem v (fun i => C.mvpolyPolyDef_12 l (y i)) β := by
  have h₁ : L ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (convex_measure_le_lem_3364 hm core_arithmetic_eq_lem_15176 hT sum_le_lem_288 C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.card_eq_lem_500 hm core_arithmetic_eq_lem_15176]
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
  obtain ⟨C, l, hC, hl⟩ := convex_measure_exists_lem_144 T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := convex_measure_exists_lem_144 (C.convex_measure_eq_lem_2172 T') ϱ hη
  have polynomialRingsDef_1172 := hC.convex_measure_mem_lem_12 c hT
  have hm₁ := C.matrix_linear_eq_lem_6294.trans hm
  have h₁ : C.matrixLinearDef_1292.Indep (C.IsAbsExistsPred216 h_step_hyp_38994) (C.IsAbsExistsPred140 𝒲) := Indep.symm (ConvexMeasureClassesNs.matrix_linear_mem_lem_2344 h c polynomialRingsDef_1172)
  have c₁ := ConvexMeasureClassesNs.matrix_linear_prop_lem_2222 c polynomialRingsDef_1172
  have c₁' := ConvexMeasureClassesNs.matrix_linear_prop_lem_1836 h c c' polynomialRingsDef_1172
  have h_eq_hyp_714 := hC'.convex_measure_mem_lem_12 c₁' (hT'.convex_measure_eq_lem_2172 C)
  have core_arithmetic_eq_of_matrix_lem_476 : |C.artinGaloisDef_40 l| ≤ η := (C.abs_le_lem_1184 hm l (by rw [FilteredRingGrading.integral_le_lem_12, m₀, mul_zero])).trans hl
  have artin_galois_le_lem_2984 : |C'.artinGaloisDef_40 l'| ≤ η :=
    (C'.abs_le_lem_1184 hm₁ l' (by rw [FilteredRingGrading.integral_le_lem_12, C.convex_measure_eq_lem_7460, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, ConvexMeasureClassesNs2 𝒲 y → ConvexMeasureClassesNs2 h_step_hyp_38994 y' →
      C'.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l y) ⊞₂ C'.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 y') = C'.mvpolyPolyDef_12 l' (C.mvpolyPolyDef_12 l (y ⊞₂ y')) := fun hy hy' => by
    rw [ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' polynomialRingsDef_1172 l hy hy', convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l _),
      ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h₁ c₁' c₁ h_eq_hyp_714 l' (hy'.convex_measure_eq_lem_2172 C) (hy.mvpolyPolyDef_12 C l), convex_measure_eq_lem_5090]
  refine ⟨{
    N := C'.matrixLinearDef_1292
    mass := C'.matrix_linear_eq_lem_6294.trans hm₁
    𝒱 := C'.IsAbsExistsPred216 (C.IsAbsExistsPred140 𝒲)
    prop_fld_496 := C'.IsAbsExistsPred140 (C.IsAbsExistsPred216 h_step_hyp_38994)
    closed := ConvexMeasureClassesNs.matrix_linear_prop_lem_1836 h₁ c₁' c₁ h_eq_hyp_714
    closed' := ConvexMeasureClassesNs.matrix_linear_prop_lem_2222 c₁' h_eq_hyp_714
    indep := Indep.symm (ConvexMeasureClassesNs.matrix_linear_mem_lem_2344 h₁ c₁' h_eq_hyp_714)
    G y := C'.convex_measure_eq_lem_2172 (C.mvpolyPolyDef_12 l y)
    G' y := C'.mvpolyPolyDef_12 l' (C.convex_measure_eq_lem_2172 y)
    steps y hy := (hy.mvpolyPolyDef_12 C l).convex_measure_eq_lem_2172 C'
    steps' y hy := (hy.convex_measure_eq_lem_2172 C).mvpolyPolyDef_12 C' l'
    small := (C'.convex_measure_le_lem_624 _).trans_le hl
    artin_galois_le_of_matrix_prime_lem := by rwa [C.convex_measure_eq_lem_6198]
    upper := fun core_arithmetic_eq_lem_15176 y y' β hy hy' => ?_
    lower := fun core_arithmetic_eq_lem_15176 y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.card_le_lem_948 hm₁ core_arithmetic_eq_lem_15176 l' artin_galois_le_lem_2984 (fun i => C.mvpolyPolyDef_12 l (y i ⊞₂ y' i)) β,
      C.card_le_lem_948 hm core_arithmetic_eq_lem_15176 l core_arithmetic_eq_of_matrix_lem_476 (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.card_le_lem_1062 hm₁ core_arithmetic_eq_lem_15176 l' artin_galois_le_lem_2984 ((C.convex_measure_eq_lem_7460 T').trans m₀') (fun a => by rw [C.convex_measure_eq_lem_1624, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.convex_measure_eq_lem_2172 T' ⊞₂ C.mvpolyPolyDef_12 l (y i ⊞₂ y' i) = C.mvpolyPolyDef_12 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' polynomialRingsDef_1172 l (hy i) (hy' i), ConvexMeasureClassesNs.convex_measure_eq_lem_1746 h c c' polynomialRingsDef_1172 l (hy i) (hs σ i),
        ConvexMeasureClassesNs.convex_measure_eq_lem_6684 h c c' polynomialRingsDef_1172 (hT'.smul c' σ) (hy' i), C.convex_measure_eq_lem_6198, convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l _),
        convex_measure_eq_lem_5090 (C.mvpolyPolyDef_12 l _),
        h₁.convex_measure_eq_lem_1594 c₁' c₁ ((hT'.convex_measure_eq_lem_2172 C).smul c₁' σ) ((hy' i).convex_measure_eq_lem_2172 C) ((hy i).mvpolyPolyDef_12 C l)]
    simp only [e]
    refine C.card_le_lem_1062 hm core_arithmetic_eq_lem_15176 l core_arithmetic_eq_of_matrix_lem_476 m₀ sum_le_lem_288 hC _ β fun τ => ?_
    simp only [fun i => (h.convex_measure_eq_lem_1594 c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end ConvexMeasureNs826
end PlacedTensorLiouville
