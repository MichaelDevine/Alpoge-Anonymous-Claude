module
public import Proofs.NumberField.NumberFieldPlaceValuationEqZero2

@[expose] public section

namespace AuxNs599

open NumberField IsDedekindDomain Real Height

variable {F : Type} [Field F] [NumberField F]

private lemma aux_eq_zero_lem_435 (v : HeightOneSpectrum (𝓞 F)) : aux_sym_7900 v (1 : F) = 0 := by
  simp [aux_sym_7900]

private lemma aux_eq_lem_4126 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  have h := aux_eq_lem_4329 v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_435] at h
  omega

private lemma log_eq_lem_7 {N : ℝ} (hN : 1 < N) (k : ℤ) :
    ((max k 0 : ℤ) : ℝ) * log N = log⁺ (N ^ k) := by
  have hl : 0 < log N := log_pos hN
  rw [show log⁺ (N ^ k) = max 0 (log (N ^ k)) from rfl, log_zpow]
  push_cast
  rw [max_mul_of_nonneg _ _ hl.le, zero_mul, max_comm]

private lemma place_log_le_of_finset_lem_3 {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, log⁺ (FinitePlace.mk v x) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w x) := by
  classical
  have hfin : (Function.support fun w : FinitePlace F ↦ log⁺ (w x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, posLog_one])
  rw [← Finset.sum_image (f := fun w : FinitePlace F ↦ log⁺ (w x))
      (fun a _ b _ h ↦ FinitePlace.mk_eq_iff.mp h),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ s.image FinitePlace.mk)
      (fun w hw ↦ by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Or.inl hw)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ posLog_nonneg

theorem ideal_log_le_of_finset_lem_4 {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (-aux_sym_7900 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h_step_12338 : ∀ v ∈ s, ((max (-aux_sym_7900 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log⁺ (FinitePlace.mk v x) := by
    intro v _
    rw [place_ideal_eq_lem_6 v hx, log_eq_lem_7]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.sum_congr rfl h_step_12338, NumberField.logHeight₁_eq]
  refine (place_log_le_of_finset_lem_3 hx s).trans (le_add_of_nonneg_left ?_)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

theorem ideal_log_le_of_finset_lem_5 {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (aux_sym_7900 v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h := ideal_log_le_of_finset_lem_4 (inv_ne_zero hx) s
  simp only [aux_eq_lem_4126 hx, neg_neg, logHeight₁_inv] at h
  exact h

end AuxNs599
