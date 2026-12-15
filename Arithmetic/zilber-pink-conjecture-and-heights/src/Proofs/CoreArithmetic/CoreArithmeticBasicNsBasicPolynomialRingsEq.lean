import Mathlib
import Proofs.PolynomialRings.BProd94
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs600CoeffNormNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.CoreArithmeticBasicNs

open scoped NNReal ENNReal Topology
open Filter TensorLiouvilleNs66.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem polynomial_rings_eq_lem_3104 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem core_arithmetic_ne_zero_lem_762 (ρ : σ → ℝ≥0) (hρ : IsPolynomialRingsLtPred8 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem coeff_norm_ne_lem (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem coeff_norm_le_lem_8 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ coeffNormSumDef_2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem sum_le_lem_660 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : coeffNormSumDef_2 ρ (-f) = coeffNormSumDef_2 ρ f := by
  simp only [coeffNormSumDef_2, map_neg, nnnorm_neg]

theorem sum_le_lem_628 (h_step_hyp_62540 : NormStruct24) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : coeffNormSumDef_2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffNormSumDef_2 ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_supp_ne_zero_lem_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((h_step_hyp_62540 σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def IsCoreArithmeticExistsPred526 (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem core_arithmetic_le_lem_796 (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : IsCoreArithmeticExistsPred526 α β = some j) : α j ≤ β := by
  unfold IsCoreArithmeticExistsPred526 at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem core_arithmetic_le_lem_4604 (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : IsCoreArithmeticExistsPred526 α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold IsCoreArithmeticExistsPred526 at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def TensorLiouvilleNs94 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if IsCoreArithmeticExistsPred526 α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def ConvexMeasureNs1340 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if IsCoreArithmeticExistsPred526 α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem coeff_eq_lem_50 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (TensorLiouvilleNs94 α j f) =
      if IsCoreArithmeticExistsPred526 α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem coeff_eq_lem_552 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (ConvexMeasureNs1340 α f) = if IsCoreArithmeticExistsPred526 α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem coeff_eq_lem_638 (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (TensorLiouvilleNs94 α j f * MvPowerSeries.monomial (α j) 1) =
      if IsCoreArithmeticExistsPred526 α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, coeff_eq_lem_50, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : IsCoreArithmeticExistsPred526 α β = some j
    · exact absurd (core_arithmetic_le_lem_796 α hs) hle
    · rw [if_neg hs]

theorem sum_eq_lem_1494 (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, TensorLiouvilleNs94 α j f * MvPowerSeries.monomial (α j) 1 + ConvexMeasureNs1340 α f := by
  ext β
  rw [map_add, map_sum]
  simp only [coeff_eq_lem_638, coeff_eq_lem_552]
  cases h : IsCoreArithmeticExistsPred526 α β with
  | none => simp
  | some ideal_zmod_eventually_lem =>
    rw [Finset.sum_eq_single ideal_zmod_eventually_lem (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ ideal_zmod_eventually_lem) h), if_pos rfl, if_neg (Option.some_ne_none ideal_zmod_eventually_lem),
      add_zero]

open Classical in
theorem coeff_norm_sum_eq_lem (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j f) * wt ρ (α j) =
      ∑' β, if IsCoreArithmeticExistsPred526 α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if IsCoreArithmeticExistsPred526 α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : IsCoreArithmeticExistsPred526 α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (core_arithmetic_le_lem_796 α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold coeffNormSumDef_2
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [coeff_eq_lem_50]
  by_cases hs : IsCoreArithmeticExistsPred526 α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, polynomial_rings_eq_lem_3104, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem sum_le_lem_296 (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j f) * wt ρ (α j) ≤ coeffNormSumDef_2 ρ f := by
  simp only [coeff_norm_sum_eq_lem]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold coeffNormSumDef_2
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : IsCoreArithmeticExistsPred526 α β with
  | none => simp
  | some ideal_zmod_eventually_lem =>
    rw [Finset.sum_eq_single ideal_zmod_eventually_lem (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ ideal_zmod_eventually_lem) h), if_pos rfl]

def ArtinGaloisNs818 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, TensorLiouvilleNs94 α j f * u j

theorem core_arithmetic_le_lem_2980 (h_step_hyp_62540 : NormStruct24) (h1b : PolynomialRingsStruct182) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, coeffNormSumDef_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : coeffNormSumDef_2 ρ (ArtinGaloisNs818 α u f) ≤ coeffNormSumDef_2 ρ f / 2 := by
  unfold ArtinGaloisNs818
  calc coeffNormSumDef_2 ρ (∑ j, TensorLiouvilleNs94 α j f * u j) ≤ ∑ j, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j f * u j) := sum_le_lem_628 h_step_hyp_62540 _ _ _
    _ ≤ ∑ j, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ coeffNormSumDef_2 ρ f / 2 := ENNReal.div_le_div_right (sum_le_lem_296 ρ α f) 2

noncomputable def mvpoly_poly_tot_deg_ne_zero_lem (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -ArtinGaloisNs818 α u (mvpoly_poly_tot_deg_ne_zero_lem α u f n)

theorem core_arithmetic_eq_lem_7440 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    mvpoly_poly_tot_deg_ne_zero_lem α u f 0 = f := rfl

theorem core_arithmetic_eq_lem_11368 (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    mvpoly_poly_tot_deg_ne_zero_lem α u f (n + 1) = -ArtinGaloisNs818 α u (mvpoly_poly_tot_deg_ne_zero_lem α u f n) := rfl

theorem core_arithmetic_le_lem_1702 (h_step_hyp_62540 : NormStruct24) (h1b : PolynomialRingsStruct182) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, coeffNormSumDef_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : coeffNormSumDef_2 ρ (mvpoly_poly_tot_deg_ne_zero_lem α u f n) ≤ 2⁻¹ ^ n * coeffNormSumDef_2 ρ f := by
  induction n with
  | zero => rw [core_arithmetic_eq_lem_7440, pow_zero, one_mul]
  | succ n ih =>
    rw [core_arithmetic_eq_lem_11368, sum_le_lem_660]
    calc coeffNormSumDef_2 ρ (ArtinGaloisNs818 α u (mvpoly_poly_tot_deg_ne_zero_lem α u f n)) ≤ coeffNormSumDef_2 ρ (mvpoly_poly_tot_deg_ne_zero_lem α u f n) / 2 :=
          core_arithmetic_le_lem_2980 h_step_hyp_62540 h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * coeffNormSumDef_2 ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * coeffNormSumDef_2 ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem coeff_eq_lem_136 (h_step_hyp_62540 : NormStruct24) (h1b : PolynomialRingsStruct182) (ρ : σ → ℝ≥0) (hρ : IsPolynomialRingsLtPred8 ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, coeffNormSumDef_2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : coeffNormSumDef_2 ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (mvpoly_poly_tot_deg_ne_zero_lem α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (coeffNormSumDef_2 ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (core_arithmetic_ne_zero_lem_762 ρ hρ β)) (Or.inl (coeff_norm_ne_lem ρ β))]
    exact (coeff_norm_le_lem_8 ρ _ β).trans (core_arithmetic_le_lem_1702 h_step_hyp_62540 h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (mvpoly_poly_tot_deg_ne_zero_lem α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (core_arithmetic_ne_zero_lem_762 ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem core_arithmetic_eq_lem_14866 {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def coeffSumDef_6 (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem coeff_sum_eq_lem_26 (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (coeffSumDef_6 G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem sum_le_lem_176 (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    coeffNormSumDef_2 ρ (coeffSumDef_6 G) ≤ ∑' i, coeffNormSumDef_2 ρ (G i) := by
  unfold coeffNormSumDef_2
  calc ∑' β, (‖MvPowerSeries.coeff β (coeffSumDef_6 G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, coeff_sum_eq_lem_26]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem coeff_sum_eq_lem_16 (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (coeffSumDef_6 G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, coeff_sum_eq_lem_26]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem coeff_sum_eq_lem_50 (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (coeffSumDef_6 G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, coeff_sum_eq_lem_26]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem coeff_eq_lem_264 (h_step_hyp_62540 : NormStruct24) (h1b : PolynomialRingsStruct182) : ArtinGaloisNs1758 := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) :=
    fun γ => coeff_eq_lem_136 h_step_hyp_62540 h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i))) := by
    intro j γ
    simp only [coeff_eq_lem_50]
    exact core_arithmetic_eq_lem_14866 _ _ (sc _)
  refine ⟨fun j => coeffSumDef_6 (fun i => TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i)), coeffSumDef_6 (fun i => ConvexMeasureNs1340 α (mvpoly_poly_tot_deg_ne_zero_lem α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (ConvexMeasureNs1340 α (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (mvpoly_poly_tot_deg_ne_zero_lem α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (sum_eq_lem_1494 α (mvpoly_poly_tot_deg_ne_zero_lem α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (mvpoly_poly_tot_deg_ne_zero_lem α u f (i + 1)) = _
      rw [core_arithmetic_eq_lem_11368, ArtinGaloisNs818, map_neg, map_sum]
    have coreArithmeticDef_2880 : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, coeff_eq_lem_638]
      exact core_arithmetic_eq_lem_14866 _ _ (sc β)
    have artin_galois_le_lem_508 : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have zmodDef_400 : Summable R := by
      simp only [hR, coeff_eq_lem_552]
      exact core_arithmetic_eq_lem_14866 _ _ (sc β)
    have IsCoreArithmeticEqPred2394 : Summable c := by rw [hc]; exact sc β
    have h_coeff_ne_zero_hyp_6 : ∀ j, MvPowerSeries.coeff β (coeffSumDef_6 (fun i => TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact coeff_sum_eq_lem_50 _ _ β
    have h_coeff_hyp_82 : ∀ j, MvPowerSeries.coeff β (coeffSumDef_6 (fun i => TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact coeff_sum_eq_lem_16 _ (u j) (sQ j) β
    have h_step_hyp_38272 : MvPowerSeries.coeff β (coeffSumDef_6 (fun i => ConvexMeasureNs1340 α (mvpoly_poly_tot_deg_ne_zero_lem α u f i))) = ∑' i, R i := by
      rw [hR, coeff_sum_eq_lem_26]
    have core_arithmetic_eq_zero_lem_46 : MvPowerSeries.coeff β f = c 0 := by simp only [hc, core_arithmetic_eq_lem_7440]
    rw [map_add, map_sum, core_arithmetic_eq_zero_lem_46, h_step_hyp_38272]
    simp only [mul_add, map_add, h_coeff_ne_zero_hyp_6, h_coeff_hyp_82]
    have h_sum_hyp_348 : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => coreArithmeticDef_2880 j).symm
    have h_sum_hyp_226 : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => artin_galois_le_lem_508 j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have h_step_hyp_11562 : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => coreArithmeticDef_2880 j) zmodDef_400]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, h_sum_hyp_348, h_sum_hyp_226, hBc, add_right_comm, h_step_hyp_11562, IsCoreArithmeticEqPred2394.tsum_eq_zero_add]
    ring
  · calc ∑ j, coeffNormSumDef_2 ρ (coeffSumDef_6 (fun i => TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact sum_le_lem_176 ρ _
      _ = ∑' i, ∑ j, coeffNormSumDef_2 ρ (TensorLiouvilleNs94 α j (mvpoly_poly_tot_deg_ne_zero_lem α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, coeffNormSumDef_2 ρ (mvpoly_poly_tot_deg_ne_zero_lem α u f i) :=
          ENNReal.tsum_le_tsum fun i => sum_le_lem_296 ρ α (mvpoly_poly_tot_deg_ne_zero_lem α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * coeffNormSumDef_2 ρ f :=
          ENNReal.tsum_le_tsum fun i => core_arithmetic_le_lem_1702 h_step_hyp_62540 h1b ρ α u hu f i
      _ = 2 * coeffNormSumDef_2 ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : IsCoreArithmeticExistsPred526 α β ≠ none := fun h => core_arithmetic_le_lem_4604 α h j hj
    rw [coeff_sum_eq_lem_26]
    simp only [coeff_eq_lem_552, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem prod_le_lem_250 (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem prod_le_lem_110 (ρ : σ → ℝ≥0) (hρ : IsPolynomialRingsLtPred8 ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem sum_prod_le_lem_8 (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem prod_le_of_sum_lem_14 (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (h_norm_le_hyp_98 : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (h_norm_le_hyp_98 i) _

end Weights

theorem core_arithmetic_eq_lem_15874 : CoeffSumStruct := by
  intro σ _ ω hω g α₀ hg h1 h_step_hyp_30152
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, h_step_hyp_13634⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := h_step_hyp_13634 ▸ prod_le_lem_110 ρ hρ
  have hc1 : c ≤ 1 := h_step_hyp_13634 ▸ sum_prod_le_lem_8 ρ
  have h_norm_le_hyp_98 : ∀ i, c ≤ ρ i := fun i => h_step_hyp_13634 ▸ prod_le_lem_250 ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, h_exp_hyp_50⟩ : ∃ M : ℝ≥0, coeffNormSumDef_2 ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, h_le_hyp_10488⟩ := hθ
  obtain ⟨t, h_step_hyp_29808⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have h_step_hyp_53094 : θ = c * t := by rw [h_step_hyp_29808]; field_simp
  have core_arithmetic_eq_lem_1284 : t < m := by
    rw [h_step_hyp_29808, div_lt_iff₀ hc0, mul_comm]
    exact h_le_hyp_10488
  have h_le_hyp_2870 : t ≤ 1 := core_arithmetic_eq_lem_1284.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := core_arithmetic_eq_lem_1284.le.trans (hm ▸ min_le_right _ _)
  have h_le_hyp_4090 : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have h_step_hyp_10294 : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [h_step_hyp_53094]
    push_cast
    rfl
  have h_abs_hyp_36 : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ h_step_hyp_30152 α hα hg0
        have hk := prod_le_of_sum_lem_14 ω hω c t hc1 h_le_hyp_2870 ρ h_norm_le_hyp_98 α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [h_step_hyp_10294]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [h_step_hyp_10294, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc coeffNormSumDef_2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum h_abs_hyp_36
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * coeffNormSumDef_2 ρ g = _
        rw [h_exp_hyp_50]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem coeff_exists_lem_16 (h_step_hyp_62540 : NormStruct24) (h_step_hyp_59336 : PolynomialRingsStruct418) (h4 : ArtinGaloisNs1758) (h_step_hyp_2706 : CoeffSumStruct) : CoeffStruct2 := by
  intro Y _ P μ hP polynomial_rings_le_of_mvpoly_poly_lem_152 hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, h_step_hyp_59272⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [h_step_hyp_59272]
  have h_mem_hyp_4208 : g ∈ IsAbsExistsPred254 (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((h_step_hyp_62540 (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have h_step_hyp_2520 : ω none = 1 := by rw [h_step_hyp_59272]; rfl
  have h_eq_hyp_6882 : ∀ y, ω (some y) = μ + 1 := by intro y; rw [h_step_hyp_59272]; rfl
  have h_step_hyp_30152 : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α coeff_ne_zero_of_val_lem hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, h_step_hyp_2520]
    simp only [h_eq_hyp_6882, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have h_step_hyp_16970 : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply coeff_ne_zero_of_val_lem
      rw [h_step_hyp_16970, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [h_step_hyp_16970]; exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ hlt)
  obtain ⟨h_step_hyp_63054, h_step_hyp_8116, h_step_hyp_30334⟩ := hf
  have h_eq_hyp_2478 := prod_le_lem_110 h_step_hyp_63054 h_step_hyp_8116
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := h_step_hyp_2706 (Option Y) ω hω g α₀ h_mem_hyp_4208 hg1 h_step_hyp_30152
  have h_eq_hyp_6872 : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (h_step_hyp_63054 k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos h_eq_hyp_2478)
  obtain ⟨θ, h_step_hyp_6120, h_ne_zero_hyp_2022, h_cont_hyp_32⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and h_eq_hyp_6872).exists
  have h_lt_hyp_184 : IsPolynomialRingsLtPred8 (fun i => θ ^ ω i) := fun i => pow_pos h_ne_zero_hyp_2022 _
  have h_le_hyp_1860 : ∀ i, θ ^ ω i ≤ h_step_hyp_63054 i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (h_cont_hyp_32.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (h_step_hyp_63054 k) := h_cont_hyp_32.le.trans (min_le_right _ _)
      _ ≤ h_step_hyp_63054 i := prod_le_lem_250 h_step_hyp_63054 i
  have hfB : f ∈ IsAbsLtPred30 (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (h_step_hyp_59336 (Option Y) _ h_step_hyp_63054 h_le_hyp_1860 f) h_step_hyp_30334
  obtain ⟨h, r, hfe, supp_coeff_le_of_mvpoly_poly_lem_80, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) h_lt_hyp_184 (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => h_step_hyp_6120) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, h_lt_hyp_184, ?_⟩
    rw [((h_step_hyp_62540 (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : coeffNormSumDef_2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * coeffNormSumDef_2 (fun i => θ ^ ω i) f := by
      simpa using supp_coeff_le_of_mvpoly_poly_lem_80
    have hb2 : coeffNormSumDef_2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (core_arithmetic_ne_zero_lem_762 _ h_lt_hyp_184 α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra coeff_ne_zero_of_val_lem
    exact hsupp α coeff_ne_zero_of_val_lem () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem core_arithmetic_eq_lem_12466 : ArtinGaloisNs1758 :=
  coeff_eq_lem_264 TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_eq_lem_892 TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_norm_sum_le_lem

theorem core_arithmetic_eq_lem_23018 : CoeffStruct2 :=
  coeff_exists_lem_16 TensorLiouvilleNs66.B.CombinatoricsGraphNs600.coeff_eq_lem_892 TensorLiouvilleNs66.B.CombinatoricsGraphNs600.combinatorics_graph_eq_lem_1136 core_arithmetic_eq_lem_12466 core_arithmetic_eq_lem_15874

end

end TensorLiouvilleNs66.B.CoreArithmeticBasicNs
