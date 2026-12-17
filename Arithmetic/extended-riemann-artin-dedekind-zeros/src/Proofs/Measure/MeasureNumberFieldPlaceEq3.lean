import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.Measure.MeasureIntegralNumberFieldMem
import Proofs.Measure.MeasurableMeasureIntegrable131
import Proofs.Measure.MeasureNumberFieldPlaceNeZero6

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem submodule_complex_eq_of_place_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_step_8671 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = aux_sym_4454 (Λ : Set K) w A ∧
      P.g = aux_sym_4454 (aux_decl_175 (M : Set K)) (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = placeFinrankFinsetDef K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = auxDef_348 K w A ∧ P.g₀ = auxDef_348 K (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', h_step_42814, hM'⟩ := aux_ne_zero_lem_1023 M hM
  have h_step_8520 : ∀ b, ‖aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := submodule_norm_le_of_complex_lem Λ M w B hw
  have h_step_51765 := continuous_of_place_complex_lem Λ hΛ w B hw A
  have h_step_47637 : ContinuousOn (aux_sym_4454 (aux_decl_175 (M : Set K))
      (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact continuous_of_place_complex_lem M' h_step_42814 _ B h_step_8520 A
  have h_step_31253 : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ aux_sym_4454 (S : Set K) u A t - auxDef_348 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := norm_exp_le_of_place_lem_3 S hS u B hu A
    have h1 : (fun t : ℝ ↦ aux_sym_4454 (S : Set K) u A t - auxDef_348 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < placeFinrankFinsetDef K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold placeFinrankFinsetDef
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := aux_sym_4454 (Λ : Set K) w A
            g := aux_sym_4454 (aux_decl_175 (M : Set K)) (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := placeFinrankFinsetDef K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := auxDef_348 K w A
            g₀ := auxDef_348 K (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := h_step_51765.locallyIntegrableOn measurableSet_Ioi
            hg_int := h_step_47637.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact submodule_complex_of_place_lem_2 Λ M hΛ hM h_step_8671 A w B hper hw hunit x hx
            hf_top := h_step_31253 Λ hΛ w hw
            hg_top := fun r ↦ by
              have := h_step_31253 M' h_step_42814 _ h_step_8520 r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end aux_sym_9369

end AuxNs288
