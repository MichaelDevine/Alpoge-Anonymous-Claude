import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1114
open CoreArithmeticNs3662
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K]

theorem ideal_submodule_abs_exists_lem (P : Place ℂ K) : P.IsIdealAbsExistsPred6 0 = 0 := by
  unfold Place.IsIdealAbsExistsPred6
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem artin_galois_eq_zero_lem_4 (P : Place ℂ K) : P.nat_deg_exists_lem 0 = 0 := by
  unfold Place.nat_deg_exists_lem
  rw [if_pos P.R.zero_mem, ideal_submodule_abs_exists_lem, Nat.cast_zero]

theorem artin_galois_eq_zero_lem_10 (L : LinearRecurrenceNs64) (P : Place ℂ K) : P.nat_deg_exists_lem 1 = 0 := by
  simpa using L.val_fld_270 ℂ K P 1 one_ne_zero

theorem artin_galois_ne_zero_lem_4 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.nat_deg_exists_lem (f * g) = P.nat_deg_exists_lem f + P.nat_deg_exists_lem g := L.val_eq_lem_308 ℂ K P f g hf hg

theorem artin_galois_eq_lem_9850 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f : K} (hf : f ≠ 0) : P.nat_deg_exists_lem f⁻¹ = -P.nat_deg_exists_lem f := by
  have := L.val_eq_lem_308 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, artin_galois_eq_zero_lem_10 L] at this
  omega

theorem sum_prod_ne_zero_lem_10 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.nat_deg_exists_lem (f / g) = P.nat_deg_exists_lem f - P.nat_deg_exists_lem g := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_4 L P hf (inv_ne_zero hg), artin_galois_eq_lem_9850 L P hg]
  omega

theorem artin_galois_eq_lem_18 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.nat_deg_exists_lem (f ^ m) = m * P.nat_deg_exists_lem f := by
  induction m with
  | zero => simp [artin_galois_eq_zero_lem_10 L]
  | succ m ih =>
    rw [pow_succ, artin_galois_ne_zero_lem_4 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem artin_galois_eq_zero_lem_668 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.nat_deg_exists_lem (f ^ m) = m * P.nat_deg_exists_lem f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, artin_galois_eq_lem_18 L P hf]
  · rw [zpow_neg, zpow_natCast, artin_galois_eq_lem_9850 L P (pow_ne_zero _ hf), artin_galois_eq_lem_18 L P hf]
    ring

theorem artin_galois_ne_zero_lem_566 (L : LinearRecurrenceNs64) (P : Place ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.nat_deg_exists_lem (algebraMap ℂ K c) = 0 := L.val_fld_270 ℂ K P c hc

theorem artin_galois_eq_lem_102 (L : LinearRecurrenceNs64) (P : Place ℂ K) {f : K} (hf : f ≠ 0) : P.nat_deg_exists_lem (-f) = P.nat_deg_exists_lem f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.val_eq_lem_308 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.val_fld_270 ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem artin_galois_iff_lem_16 (P : Place ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.suppSumProdDef n f ↔ n ≤ P.nat_deg_exists_lem f := by
  simp [Place.suppSumProdDef, hf]

theorem matrix_linear_eq_lem_12404 (P : Place ℂ K) (n : ℤ) : P.suppSumProdDef n 0 := Or.inl rfl

theorem matrix_linear_eq_lem_9004 (L : LinearRecurrenceNs64) (P : Place ℂ K) {n : ℤ} {f : K} (h : P.suppSumProdDef n f) : P.suppSumProdDef n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [artin_galois_iff_lem_16 P hf] at h
    rw [artin_galois_iff_lem_16 P (neg_ne_zero.2 hf), artin_galois_eq_lem_102 L P hf]
    exact h

theorem matrix_linear_eq_lem_11100 (L : LinearRecurrenceNs64) (P : Place ℂ K) {n : ℤ} {f g : K} (hf : P.suppSumProdDef n f) (hg : P.suppSumProdDef n g) :
    P.suppSumProdDef n (f + g) := L.artinGaloisDef_482 ℂ K P n f g hf hg

theorem matrix_linear_eq_lem_4472 (L : LinearRecurrenceNs64) (P : Place ℂ K) {n : ℤ} {f g : K} (hf : P.suppSumProdDef n f) (hg : P.suppSumProdDef n g) :
    P.suppSumProdDef n (f - g) := by
  rw [sub_eq_add_neg]
  exact matrix_linear_eq_lem_11100 L P hf (matrix_linear_eq_lem_9004 L P hg)

theorem sum_mem_lem_1812 (P : Place ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.suppSumProdDef m f) : P.suppSumProdDef n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem matrix_linear_not_lem_26 (L : LinearRecurrenceNs64) (P : Place ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.suppSumProdDef 1 (algebraMap ℂ K c) := by
  rw [artin_galois_iff_lem_16 P ((map_ne_zero (algebraMap ℂ K)).2 hc), artin_galois_ne_zero_lem_566 L P hc]
  omega

theorem matrix_linear_ne_zero_lem_744 (P : Place ℂ K) {t : K} (ht : P.nat_deg_exists_lem t = 1) : t ≠ 0 := by
  rintro rfl
  rw [artin_galois_eq_zero_lem_4] at ht
  omega

theorem matrix_linear_ne_lem_12 (L : LinearRecurrenceNs64) (P : Place ℂ K) {t : K} (ht : P.nat_deg_exists_lem t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, artin_galois_eq_zero_lem_4] at ht
    omega
  · rw [artin_galois_ne_zero_lem_566 L P c0] at ht
    omega

end Arithmetic2.EffectiveForm.MatrixLinearNs1114
