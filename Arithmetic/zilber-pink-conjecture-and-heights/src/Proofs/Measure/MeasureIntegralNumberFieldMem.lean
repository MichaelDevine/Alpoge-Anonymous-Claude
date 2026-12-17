import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureIntegralNumberField13
import Proofs.Measure.MeasureNumberFieldPlace18
import Proofs.NumberField.NumberFieldPlaceTraceLe7
import Proofs.Measure.MeasureNumberFieldPlaceEq7
import Proofs.Measure.MeasureNumberFieldPlaceEq5
import Proofs.Measure.MeasureNumberFieldPlaceNeZero6

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma place_exp_mem_of_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (aux_sym_10876 y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * aux_sym_9940 y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * aux_sym_9940 y v.1)⁻¹) =
      t ^ placeFinrankFinsetDef K A * ∏ v ∈ A, Real.exp (aux_sym_10876 (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * aux_sym_9940 y v = Real.exp (aux_sym_10876 y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, aux_sym_9940]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, eq_of_place_lem_29, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (aux_sym_10876 y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (aux_sym_10876 y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * aux_sym_10876 y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * aux_sym_10876 y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [place_sum_eq_zero_lem, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(aux_sym_10876 y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, aux_sym_10876 y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -aux_sym_10876 y v.1 / 2 = -(∑ v ∈ A, aux_sym_10876 y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, placeFinrankFinsetDef]
  ring

private lemma submodule_complex_of_place_lem (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (h_step_8671 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    auxDef_3914 A y * aux_sym_153 (Λ : Set K) w A (fun v ↦ 1 / t * aux_sym_9940 y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ placeFinrankFinsetDef K A : ℝ) : ℂ)) *
        (auxDef_3914 A (-y) * aux_sym_153 (aux_decl_175 (M : Set K))
          (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * aux_sym_9940 (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * aux_sym_9940 y v := fun v ↦ by unfold aux_sym_9940; positivity
  have hinv : (fun v ↦ (1 / t * aux_sym_9940 y v)⁻¹) = fun v ↦ t * aux_sym_9940 (-y) v := by
    funext v
    simp only [aux_sym_9940, eq_of_place_lem_29, Real.exp_neg]
    field_simp
  rw [place_submodule_mem_of_norm_lem Λ M hΛ hM h_step_8671 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (place_exp_mem_of_finset_lem A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold auxDef_3914
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * aux_sym_153 (aux_decl_175 (M : Set K))
          (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * aux_sym_9940 (-y) v)) * hs

theorem submodule_complex_of_place_lem_2 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (h_step_8671 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    aux_sym_4454 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ placeFinrankFinsetDef K A : ℝ) : ℂ)) *
        aux_sym_4454 (aux_decl_175 (M : Set K)) (aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, h_step_25552⟩ := aux_ne_zero_lem_1023 M hM
  set ŵ := aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with h_step_27583
  have h_step_25630 : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ aux_sym_9062 Λ M hM h_step_8671 A w hper hunit ε a (by rw [← h_step_25552]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    auxDef_3914 A y * aux_sym_153 (aux_decl_175 (M : Set K)) ŵ A (fun v ↦ t * aux_sym_9940 y v) with hh
  have h_step_12871 : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← h_step_25552]
    exact of_place_complex_lem M' ŵ A h_step_25630 t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (aux_sym_1128 K)
      (volume : Measure (logSpace K)) := by
    unfold aux_sym_1128
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' aux_sym_1128 K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : aux_sym_4454 (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ placeFinrankFinsetDef K A : ℝ) : ℂ)) *
        ∫ y in aux_sym_1128 K, h (-y) := by
    unfold aux_sym_4454
    rw [← integral_const_mul]
    congr 1
    funext y
    exact submodule_complex_of_place_lem Λ M hΛ hM h_step_8671 A w B hper hw t ht y
  have hneg : ∫ y in aux_sym_1128 K, h (-y) = ∫ y in Neg.neg ⁻¹' aux_sym_1128 K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (aux_sym_1128 K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' aux_sym_1128 K, h y = ∫ y in aux_sym_1128 K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact h_step_12871 x ε
  rw [key, hneg, hfd]
  rfl

end aux_sym_9369

end AuxNs288
