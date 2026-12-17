module
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.NumberField.NumberFieldValuationIdealEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs5246

variable {L : Type} [Field L] [NumberField L]

theorem aux_eq_zero_lem_691 (w : aux_sym_7730 L) : aux_sym_61 w (1 : L) = 0 := by
  unfold aux_sym_61
  rw [map_one, WithZero.log_one, neg_zero]

theorem aux_eq_lem_1985 (w : aux_sym_7730 L) {y : L} (hy : y ≠ 0) : aux_sym_61 w y⁻¹ = -aux_sym_61 w y := by
  have h := aux_sym_3881 w hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, aux_eq_zero_lem_691] at h
  omega

theorem le_of_alg_hom_lem_31 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (γ y) ≤ 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_le _ (hγ y hy).le hy

theorem lt_of_alg_hom_lem_21 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (γ y) < 1 := by
  rw [← sub_add_cancel (γ y) y]
  exact Valuation.map_add_lt _ (hγ y hy.le) hy

theorem le_of_alg_hom_lem_53 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 ≤ aux_sym_61 w y) : 0 ≤ aux_sym_61 w (γ y) :=
  (aux_iff_lem_1200 w ((map_ne_zero γ).2 hy)).1.1
    (le_of_alg_hom_lem_31 hγ ((aux_iff_lem_1200 w hy).1.2 h))

theorem lt_of_alg_hom_lem_27 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {y : L} (hy : y ≠ 0)
    (h : 0 < aux_sym_61 w y) : 0 < aux_sym_61 w (γ y) := by
  have h_step_32959 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have aux_sym_6589 : w.valuation L y < 1 := lt_of_le_of_ne ((aux_iff_lem_1200 w hy).1.2 h.le)
    fun he => by
      have := (aux_iff_lem_1200 w hy).2.1 he
      omega
  have hv' := lt_of_alg_hom_lem_21 hγ aux_sym_6589
  have h1 := (aux_iff_lem_1200 w h_step_32959).1.1 hv'.le
  have h2 : aux_sym_61 w (γ y) ≠ 0 := fun h0 => hv'.ne ((aux_iff_lem_1200 w h_step_32959).2.2 h0)
  omega

theorem eq_of_alg_hom_lem_183 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : aux_sym_61 w y = aux_sym_61 w z) : aux_sym_61 w (γ y) = aux_sym_61 w (γ z) := by
  have h_step_32959 : γ y ≠ 0 := (map_ne_zero γ).2 hy
  have h_step_35705 : γ z ≠ 0 := (map_ne_zero γ).2 hz
  have a := le_of_alg_hom_lem_53 hγ (div_ne_zero hy hz) (by rw [aux_eq_lem_6547 w hy hz]; omega)
  have b := le_of_alg_hom_lem_53 hγ (div_ne_zero hz hy) (by rw [aux_eq_lem_6547 w hz hy]; omega)
  rw [map_div₀, aux_eq_lem_6547 w h_step_32959 h_step_35705] at a
  rw [map_div₀, aux_eq_lem_6547 w h_step_35705 h_step_32959] at b
  omega

theorem eq_of_alg_hom_lem_10 {w : aux_sym_7730 L} {γ : L ≃ₐ[ℚ] L} (hγ : auxDef_11916 w γ) {π : L} (hπ : aux_sym_61 w π = 1)
    {y : L} (hy : y ≠ 0) : aux_sym_61 w (γ y) = aux_sym_61 w y * aux_sym_61 w (γ π) := by
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [aux_sym_61] at hπ
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (aux_sym_61 w y)
  · have h1 : aux_sym_61 w y = aux_sym_61 w (π ^ n) := by rw [aux_eq_lem_16617, hπ, hn, mul_one]
    rw [eq_of_alg_hom_lem_183 hγ hy (pow_ne_zero                   n aux_sym_5293) h1, map_pow, aux_eq_lem_16617, hn]
  · have h1 : aux_sym_61 w y⁻¹ = aux_sym_61 w (π ^ n) := by rw [aux_eq_lem_1985 w hy, aux_eq_lem_16617, hπ, hn, mul_one, neg_neg]
    have h2 := eq_of_alg_hom_lem_183 hγ (inv_ne_zero                 hy) (pow_ne_zero n aux_sym_5293) h1
    rw [map_inv₀, aux_eq_lem_1985 w ((map_ne_zero              γ).2 hy), map_pow, aux_eq_lem_16617] at h2
    rw [hn]
    linear_combination -h2

end aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_14802 : aux_sym_5167.aux_sym_10678.AuxNs6472.numberFieldAlgHomDef_19 := by
  intro L _ _ w γ hγ y
  obtain ⟨π, aux_sym_681⟩ := w.valuation_exists_uniformizer L
  have hπ : aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w π = 1 := by
    unfold aux_sym_5167.aux_sym_10678.Core.aux_sym_61
    rw [aux_sym_681]
    simp
  have aux_sym_5293 : π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [aux_sym_5167.aux_sym_10678.Core.aux_sym_61] at hπ
  have hk : 0 < aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w (γ π) :=
    aux_sym_5167.aux_sym_10678.AuxNs6472.lt_of_alg_hom_lem_27 hγ aux_sym_5293 (by rw [hπ]; exact one_pos)
  have h1 := aux_sym_5167.aux_sym_10678.AuxNs6472.eq_of_alg_hom_lem_10 hγ hπ ((map_ne_zero γ.symm).2 aux_sym_5293)
  rw [AlgEquiv.apply_symm_apply, hπ] at h1
  have aux_sym_6640 : aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w (γ π) = 1 := by
    have ha : 1 ≤ aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w (γ.symm π) := by
      by_contra hc
      have hc' : aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w (γ.symm π) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_right hc' hk.le]
    have hk' : 1 ≤ aux_sym_5167.aux_sym_10678.Core.aux_sym_61 w (γ π) := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hk')]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have h2 := aux_sym_5167.aux_sym_10678.AuxNs6472.eq_of_alg_hom_lem_10 hγ hπ hy
    rw [aux_sym_6640, mul_one] at h2
    unfold aux_sym_5167.aux_sym_10678.Core.aux_sym_61 at h2
    rw [← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 ((map_ne_zero γ).2 hy)),
      ← WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)]
    congr 1
    omega
