import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceMemPart2
import Proofs.ZetaLSeries.DeductionZetaLseriesEqPart2
import Proofs.WittSubspace.DeductionWittSubspaceEqPart2

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma sqrt_eq_lem_4 (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  have matrix_linear_eq_lem_13958 : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have coreArithmeticDef_430 : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, Complex.ofReal_exp]
    push_cast
    ring_nf
  have h_log_hyp_50 : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), h_log_hyp_50, e D hD, e D hD, e c hc, e a ha, coreArithmeticDef_430, matrix_linear_eq_lem_13958]
  simp only [one_div, mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zeta_lseries_eq_lem_38 (L : AddSubgroup K) (b : K)
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    infPlaceCardSumDef L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold infPlaceCardSumDef
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

theorem dedekind_zeta_discr_lt_of_diff_lem (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, matrix_eq_zero_lem_168, hζ, h_sum_hyp_218⟩ := dedekind_zeta_ideal_norm_ideal_exists_lem K
  obtain ⟨ρ, ρ', hP⟩ := diff_lt_of_inf_place_ideal_lem K
  have key := fun i => hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (matrix_eq_zero_lem_168 i) (matrix_eq_zero_lem_168 i) le_rfl (by simp)
    (by simp) (by simp [infPlaceProdInfPlaceDef])
  choose E Ê hE h_step_hyp_59994 h_step_hyp_48128 h_step_hyp_51600 h_prod_mem_hyp_4 using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h_le_hyp_1950 : ∀ i, 0 < ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := FractionalIdeal.absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      exact matrix_eq_zero_lem_168 i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have h_ne_zero_hyp_106 : ∀ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast (h_le_hyp_1950 i).ne'
  have h_finrank_ne_zero_hyp_2 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_lt_hyp_150 : ∀ i s, 1 < s.re → E i s = s * (s - 1) * cardInfPlaceDef_2 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      absSumDef_20 (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_step_hyp_48128 i s hs]
    simp only [infPlaceProdInfPlaceDef, Finset.prod_empty, mul_one]
  have h_lt_hyp_2218 : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * cardInfPlaceDef_2 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      absSumDef_20 (matrix_linear_eq_lem_88 (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_step_hyp_51600 i s hs]
    congr 1
    unfold absSumDef_20
    refine tsum_congr fun x => ?_
    congr 1
    simp only [infPlaceProdInfPlaceDef, Finset.prod_empty, mul_one]
    exact zeta_lseries_eq_lem_38 _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (h_prod_mem_hyp_4 i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_ratCast]
    congr 1
    push_cast
    ring
  have h_step_hyp_3694 : ∀ i s, Ê i s = (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have coeff_ne_zero_of_val_lem : ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (h_le_hyp_1950 i) hD) (h_le_hyp_1950 (σ i))
      exact_mod_cast this.ne'
    have h := witt_subspace_eq_of_diff_lem (h_step_hyp_59994 i)
      ((differentiable_id.const_cpow (Or.inl coeff_ne_zero_of_val_lem)).mul (hE (σ i))) (fun s hs => by
        dsimp only [Pi.mul_apply, id_eq]
        rw [h_lt_hyp_2218 i s hs, h_sum_hyp_218 i s hs, h_lt_hyp_150 (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ => ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl h_finrank_ne_zero_hyp_2)).mul
      (differentiable_id.const_cpow (Or.inl (h_ne_zero_hyp_106 i)))).mul (hE i)
  · intro s
    simp only
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel i (1 - s), sub_sub_cancel, h_step_hyp_3694 i s]
    have hc := sqrt_eq_lem_4 _ _ _ (h_le_hyp_1950 i) hD (h_le_hyp_1950 (σ i)) s
    rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : cardInfPlaceDef_2 (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [cardInfPlaceDef_2]
    rw [hζ s hs]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_lt_hyp_150 i s hs, hg]
    ring

end ZetaLSeriesNs44

end Deduction
