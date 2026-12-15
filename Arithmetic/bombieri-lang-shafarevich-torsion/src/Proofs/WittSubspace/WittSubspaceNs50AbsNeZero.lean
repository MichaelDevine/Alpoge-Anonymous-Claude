module

public import Proofs.WittSubspace.WittSubspaceNs50WittSubspaceNs184

public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
open NumberField Ideal

namespace WittSubspaceNs348

variable {F : Type} [Field F] [NumberField F]

theorem abs_ne_zero_lem_222 (w : FinitePlace F) : (1 : ℝ) ≤ (absNorm w.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le

theorem ideal_log_le_of_fin_place_lem (w : FinitePlace F) {I : Ideal (𝓞 F)} {y : 𝓞 F} (hy : y ∈ I) (hy0 : y ≠ 0) :
    Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I) ≤
      -Real.log (w (y : F)) := by
  have h_mem_hyp_2074 : span {y} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hy0
  have matrix_linear_le_lem_796 := FinitePlace.apply_mul_absNorm_pow_eq_one w hy0
  have hN := abs_ne_zero_lem_222 w
  have hmul : multiplicity w.maximalIdeal.asIdeal I ≤ multiplicity w.maximalIdeal.asIdeal (span {y}) := by
    have hfin : FiniteMultiplicity w.maximalIdeal.asIdeal (span {y}) :=
      FiniteMultiplicity.of_prime_left w.maximalIdeal.prime h_mem_hyp_2074
    refine hfin.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd _ _).trans ?_)
    exact Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hy)
  have hneg : -Real.log (w (y : F)) =
      Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal (span {y})) := by
    rw [← Real.log_inv, eq_inv_of_mul_eq_one_right matrix_linear_le_lem_796]
  rw [hneg]
  exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hN) _) (pow_le_pow_right₀ hN hmul)

theorem fin_place_ideal_finite_of_prod_lem {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (absNorm I : ℝ) = ∏ᶠ w : FinitePlace F,
      (absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I := by
  conv_lhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hI]
  have h := ((Nat.castRingHom ℝ).toMonoidHom.comp absNorm.toMonoidHom).map_finprod
    (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI id)
  simpa using h

end WittSubspaceNs348

open WittSubspaceNs348 in
theorem submodule_log_abs_eq_lem : WittSubspaceNs348 := by
  intro F φ _ _ _ I x hx b
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [absNorm_bot, Nat.cast_zero, Real.log_zero, ← finsum_neg_distrib]
    exact finsum_nonneg fun w => absurd ((Submodule.mem_bot _).mp (hx (b w)).1) (hx (b w)).2
  rw [fin_place_ideal_finite_of_prod_lem hI,
    Real.log_finprod fun w => pow_pos (lt_of_lt_of_le one_pos (abs_ne_zero_lem_222 w)) _, ← finsum_neg_distrib]
  refine finsum_le_finsum ?_ ?_ fun w => ideal_log_le_of_fin_place_lem w (hx (b w)).1 (hx (b w)).2
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI
      fun J => (absNorm J : ℝ)) fun w hw h => hw ?_
    simp [h]
  · refine Set.Finite.subset (Set.finite_iUnion fun f => FinitePlace.hasFiniteMulSupport_int (hx f).2)
      fun w hw => Set.mem_iUnion.mpr ⟨b w, fun h => hw ?_⟩
    simp [h]

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs50
