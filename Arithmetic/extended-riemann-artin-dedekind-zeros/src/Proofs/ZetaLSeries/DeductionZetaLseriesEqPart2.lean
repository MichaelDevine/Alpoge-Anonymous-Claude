import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionIdealNormIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum
import Proofs.WittSubspace.DeductionIdealEq34
import Proofs.WittSubspace.DeductionIdealAbsEq
import Proofs.WittSubspace.DeductionIdealNeZeroPart2

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma zeta_lseries_eq_lem_78 (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : absSumDef_20 S W s = absSumDef_20 S W' s := by
  unfold absSumDef_20
  congr 1
  funext x
  rw [h x x.2.1]

theorem dedekind_zeta_ideal_norm_ideal_exists_lem (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          absSumDef_20 (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → absSumDef_20 (matrix_linear_eq_lem_88 (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          absSumDef_20 (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_log_height_sum_hyp_2
  have h_eq_hyp_5164 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have h_ideal_ne_zero_hyp : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    h_ideal_ne_zero_hyp i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := ideal_ne_zero_of_bij_lem J h_eq_hyp_5164
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (h_ideal_ne_zero_hyp i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).modulus := fun i ↦ by
      have h1 : (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← ZetaLSeriesNs6.dedekind_zeta_eq_lem_8 (K := K) s, ideal_norm_ideal_eq_of_coprime_lem (ZetaLSeriesNs6.mvpoly_poly_eq_lem K) J h_eq_hyp_5164 hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine zeta_lseries_eq_lem_78 _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, witt_subspace_eq_of_ideal_lem_20]
    show wittSubspaceDef_628 (ZetaLSeriesNs6.mvpoly_poly_eq_lem K) a / 1 * infPlaceProdInfPlaceDef ∅ (a : K) = 1
    rw [inf_place_eq_lem_6, div_one, mul_one, wittSubspaceDef_628]
    by_cases ha : a = 0
    · simp [ha, ZetaLSeriesNs6.mvpoly_poly_eq_lem]
    · simp [ha, ZetaLSeriesNs6.mvpoly_poly_eq_lem, inf_place_eq_lem_6]
  · intro i s hs
    obtain ⟨α, hα, h_sum_hyp_218⟩ := hσ i
    have coeff_ne_zero_of_val_lem : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (h_ideal_ne_zero_hyp i)
    have habs := ideal_norm_ideal_discr_eq_lem_10 _ coeff_ne_zero_of_val_lem
    rw [h_sum_hyp_218, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [ideal_eq_lem_34 _ coeff_ne_zero_of_val_lem, h_sum_hyp_218, ideal_abs_eq_lem_4 α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have h_eq_hyp_322 : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← h_eq_hyp_322, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg polynomial_rings_eq_lem_1442]
    exact Real.pi_pos.ne

end ZetaLSeriesNs44

end Deduction
