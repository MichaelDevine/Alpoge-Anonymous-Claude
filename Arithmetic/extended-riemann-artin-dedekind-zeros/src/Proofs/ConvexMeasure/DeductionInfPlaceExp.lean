import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.WittSubspace.DeductionExpNormLe
import Proofs.WittSubspace.DeductionWittSubspaceInf
import Proofs.WittSubspace.DeductionWittSubspaceEqPart4
import Proofs.WittSubspace.DeductionIdealNeZero

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma inf_place_exp_prod_mem_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (infPlaceSumInfPlaceDef y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * expInfPlaceDef y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * expInfPlaceDef y v.1)⁻¹) =
      t ^ infPlaceFinrankCardDef_2 K A * ∏ v ∈ A, Real.exp (infPlaceSumInfPlaceDef (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * expInfPlaceDef y v = Real.exp (infPlaceSumInfPlaceDef y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, expInfPlaceDef]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, inf_place_log_eq_lem, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (infPlaceSumInfPlaceDef y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (infPlaceSumInfPlaceDef y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * infPlaceSumInfPlaceDef y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * infPlaceSumInfPlaceDef y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [inf_place_eq_zero_of_sum_lem, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(infPlaceSumInfPlaceDef y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, infPlaceSumInfPlaceDef y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -infPlaceSumInfPlaceDef y v.1 / 2 = -(∑ v ∈ A, infPlaceSumInfPlaceDef y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, infPlaceFinrankCardDef_2]
  ring

private lemma ideal_norm_ideal_eq_of_inf_place_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_le_hyp_2354 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    IsAbsLtPred12 A y * matrixLinearDef_20 (Λ : Set K) w A (fun v ↦ 1 / t * expInfPlaceDef y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ infPlaceFinrankCardDef_2 K A : ℝ) : ℂ)) *
        (IsAbsLtPred12 A (-y) * matrixLinearDef_20 (matrix_linear_eq_lem_88 (M : Set K))
          (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expInfPlaceDef (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * expInfPlaceDef y v := fun v ↦ by unfold expInfPlaceDef; positivity
  have hinv : (fun v ↦ (1 / t * expInfPlaceDef y v)⁻¹) = fun v ↦ t * expInfPlaceDef (-y) v := by
    funext v
    simp only [expInfPlaceDef, inf_place_log_eq_lem, Real.exp_neg]
    field_simp
  rw [inf_place_ideal_norm_ideal_eq_lem Λ M hΛ hM h_le_hyp_2354 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (inf_place_exp_prod_mem_lem A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold IsAbsLtPred12
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * matrixLinearDef_20 (matrix_linear_eq_lem_88 (M : Set K))
          (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expInfPlaceDef (-y) v)) * hs

theorem ideal_norm_ideal_eq_of_inf_place_lem_6 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_hyp_2354 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    infPlaceDef_20 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ infPlaceFinrankCardDef_2 K A : ℝ) : ℂ)) *
        infPlaceDef_20 (matrix_linear_eq_lem_88 (M : Set K)) (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, h_step_hyp_28914⟩ := ideal_ne_zero_lem_28 M hM
  set ŵ := infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with h_step_hyp_31260
  have h_eq_hyp_4464 : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ submodule_eq_of_inf_place_ideal_lem_2 Λ M hM h_le_hyp_2354 A w hper hunit ε a (by rw [← h_step_hyp_28914]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    IsAbsLtPred12 A y * matrixLinearDef_20 (matrix_linear_eq_lem_88 (M : Set K)) ŵ A (fun v ↦ t * expInfPlaceDef y v) with hh
  have h_step_hyp_14604 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← h_step_hyp_28914]
    exact witt_subspace_eq_of_inf_place_ideal_lem M' ŵ A h_eq_hyp_4464 t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (infPlaceDef_4 K)
      (volume : Measure (logSpace K)) := by
    unfold infPlaceDef_4
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' infPlaceDef_4 K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : infPlaceDef_20 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ infPlaceFinrankCardDef_2 K A : ℝ) : ℂ)) *
        ∫ y in infPlaceDef_4 K, h (-y) := by
    unfold infPlaceDef_20
    rw [← integral_const_mul]
    congr 1
    funext y
    exact ideal_norm_ideal_eq_of_inf_place_lem Λ M hΛ hM h_le_hyp_2354 A w B hper hw t ht y
  have hneg : ∫ y in infPlaceDef_4 K, h (-y) = ∫ y in Neg.neg ⁻¹' infPlaceDef_4 K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (infPlaceDef_4 K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' infPlaceDef_4 K, h y = ∫ y in infPlaceDef_4 K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact h_step_hyp_14604 x ε
  rw [key, hneg, hfd]
  rfl

end ZetaLSeriesNs44

end Deduction
