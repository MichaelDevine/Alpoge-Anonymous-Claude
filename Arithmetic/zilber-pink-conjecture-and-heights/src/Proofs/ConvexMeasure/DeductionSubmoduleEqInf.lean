import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.ConvexMeasure.DeductionInfPlaceExp
import Proofs.ConvexMeasure.DeductionMeasurable58
import Proofs.WittSubspace.DeductionIdealNeZero

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem submodule_eq_of_inf_place_ideal_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_le_hyp_2354 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = infPlaceDef_20 (Λ : Set K) w A ∧
      P.g = infPlaceDef_20 (matrix_linear_eq_lem_88 (M : Set K)) (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = infPlaceFinrankCardDef_2 K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = polynomialRingsDef_56 K w A ∧ P.g₀ = polynomialRingsDef_56 K (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', h_ne_zero_hyp_1564, hM'⟩ := ideal_ne_zero_lem_28 M hM
  have h_norm_hyp_22 : ∀ b, ‖infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := submodule_norm_le_of_ideal_lem Λ M w B hw
  have h_eq_hyp_9054 := cont_prop_of_inf_place_ideal_lem Λ hΛ w B hw A
  have h_cont_hyp_242 : ContinuousOn (infPlaceDef_20 (matrix_linear_eq_lem_88 (M : Set K))
      (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact cont_prop_of_inf_place_ideal_lem M' h_ne_zero_hyp_1564 _ B h_norm_hyp_22 A
  have h_exists_hyp_268 : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ infPlaceDef_20 (S : Set K) u A t - polynomialRingsDef_56 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := exp_norm_le_of_inf_place_ideal_lem S hS u B hu A
    have h1 : (fun t : ℝ ↦ infPlaceDef_20 (S : Set K) u A t - polynomialRingsDef_56 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < infPlaceFinrankCardDef_2 K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold infPlaceFinrankCardDef_2
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := infPlaceDef_20 (Λ : Set K) w A
            g := infPlaceDef_20 (matrix_linear_eq_lem_88 (M : Set K)) (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := infPlaceFinrankCardDef_2 K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := polynomialRingsDef_56 K w A
            g₀ := polynomialRingsDef_56 K (infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := h_eq_hyp_9054.locallyIntegrableOn measurableSet_Ioi
            hg_int := h_cont_hyp_242.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact ideal_norm_ideal_eq_of_inf_place_lem_6 Λ M hΛ hM h_le_hyp_2354 A w B hper hw hunit x hx
            hf_top := h_exists_hyp_268 Λ hΛ w hw
            hg_top := fun r ↦ by
              have := h_exists_hyp_268 M' h_ne_zero_hyp_1564 _ h_norm_hyp_22 r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZetaLSeriesNs44

end Deduction
