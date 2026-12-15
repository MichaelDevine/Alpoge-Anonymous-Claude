module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

variable {L : Type} [Field L] [NumberField L]

theorem artin_galois_eq_zero_lem_278 (w : CoreArithmeticInjNs2 L) : nat_deg_exists_lem w (1 : L) = 0 := by
  unfold nat_deg_exists_lem
  rw [map_one, WithZero.log_one, neg_zero]

theorem core_arithmetic_eq_lem_2880 (w : CoreArithmeticInjNs2 L) {y : L} (hy : y ≠ 0) : nat_deg_exists_lem w y⁻¹ = -nat_deg_exists_lem w y := by
  have h := witt_subspace_eq_lem_1188 w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, artin_galois_eq_zero_lem_278] at h
  omega

theorem val_le_lem_66 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem val_lt_lem_168 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem core_arithmetic_le_lem_3374 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ nat_deg_exists_lem w y) : 0 ≤ nat_deg_exists_lem w (γ y) :=
  (val_iff_lem_292 w ((map_ne_zero γ).2 hy)).1.1
    (val_le_lem_66 hγ ((val_iff_lem_292 w hy).1.2 h))

theorem core_arithmetic_lt_lem_708 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < nat_deg_exists_lem w y) : 0 < nat_deg_exists_lem w (γ y) := by
  have h_step_hyp_37332 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have core_arithmetic_eq_lem_15176 : w.valuation L y < 1 := lt_of_le_of_ne ((val_iff_lem_292 w hy).1.2 h.le)
    fun he => by
      have := (val_iff_lem_292 w hy).2.1 he
      omega
  have hv' := val_lt_lem_168 hγ core_arithmetic_eq_lem_15176
  have h1 := (val_iff_lem_292 w h_step_hyp_37332).1.1 hv'.le
  have h2 : nat_deg_exists_lem w (γ y) ≠ 0 := fun h0 => hv'.ne ((val_iff_lem_292 w h_step_hyp_37332).2.2 h0)
  omega

theorem core_arithmetic_eq_lem_15660 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : nat_deg_exists_lem w y = nat_deg_exists_lem w z) : nat_deg_exists_lem w (γ y) = nat_deg_exists_lem w (γ z) := by
  have h_step_hyp_37332 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have h_step_hyp_40438 : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := core_arithmetic_le_lem_3374 hγ (div_ne_zero hy hz) (by rw [witt_subspace_eq_lem_1392 w hy hz]; omega)
  have b := core_arithmetic_le_lem_3374 hγ (div_ne_zero hz hy) (by rw [witt_subspace_eq_lem_1392 w hz hy]; omega)
  rw [map_div₀, witt_subspace_eq_lem_1392 w h_step_hyp_37332 h_step_hyp_40438] at a
  rw [map_div₀, witt_subspace_eq_lem_1392 w h_step_hyp_40438 h_step_hyp_37332] at b
  omega

theorem core_arithmetic_eq_lem_918 {w : CoreArithmeticInjNs2 L} {γ : L ≃ₐ[ℚ] L} (hγ : IsCoreArithmeticLePred428 w γ) {π : L} (hπ : nat_deg_exists_lem w π = 1)
    {y : L} (hy : y ≠ 0) : nat_deg_exists_lem w (γ y) = nat_deg_exists_lem w y * nat_deg_exists_lem w (γ π) := by
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [nat_deg_exists_lem] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (nat_deg_exists_lem w y)
  · have h1 : nat_deg_exists_lem w y = nat_deg_exists_lem w (π ^ n) := by rw [witt_subspace_eq_lem_3564, hπ, hn, mul_one]
    rw [core_arithmetic_eq_lem_15660 hγ hy (pow_ne_zero                   n nat_deg_lt_fld_2) h1, map_pow, witt_subspace_eq_lem_3564, hn]
  · have h1 : nat_deg_exists_lem w y⁻¹ = nat_deg_exists_lem w (π ^ n) := by rw [core_arithmetic_eq_lem_2880 w hy, witt_subspace_eq_lem_3564, hπ, hn, mul_one, neg_neg]
    have h2 := core_arithmetic_eq_lem_15660 hγ (inv_ne_zero                 hy) (pow_ne_zero n nat_deg_lt_fld_2) h1
    rw [map_inv₀, core_arithmetic_eq_lem_2880 w ((map_ne_zero              γ).2 hy), map_pow, witt_subspace_eq_lem_3564] at h2
    rw [hn]
    linear_combination -h2

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.core_arithmetic_eq_lem_11448 : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ValStruct56 := by
  intro L _ _ w γ hγ y
  obtain ⟨π, prop_fld_54⟩ := w.valuation_exists_uniformizer L
  have hπ : Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w π = 1 := by
    unfold Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem
    rw [prop_fld_54]
    simp
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem] at hπ
  have hk : 0 < Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w (γ π) :=
    Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.core_arithmetic_lt_lem_708 hγ nat_deg_lt_fld_2 (by rw [hπ]; exact one_pos)
  have h1 := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.core_arithmetic_eq_lem_918 hγ hπ ((map_ne_zero γ.symm).2 nat_deg_lt_fld_2)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have schemes_curves_mem_lem_272 : Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w (γ π) = 1 := by
    have ha : 1 ≤ Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w (γ.symm π) := by
      by_contra hc
      have hc' : Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.core_arithmetic_eq_lem_918 hγ hπ hy
    rw [schemes_curves_mem_lem_272, mul_one] at h2
    unfold Arithmetic2.WittSubspaceWeightNs10.Core.nat_deg_exists_lem at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
