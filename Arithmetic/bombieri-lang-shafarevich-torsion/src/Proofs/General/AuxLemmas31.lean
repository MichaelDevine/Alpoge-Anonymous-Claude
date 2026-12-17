module
public import Proofs.NumberField.NumberFieldComputableCard

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma aux_lem_33332 {ε K K' : ℝ} (h : NaturalInequalityAtInternal ε K) (hK : K ≤ K') : NaturalInequalityAtInternal ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma aux_eq_lem_8252 {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma aux_lem_9443 {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [aux_eq_lem_8252 hδ, h2]
  field_simp
  ring

private lemma aux_le_lem_2250 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [aux_eq_lem_8252 hδ, h2]
  linarith

private lemma aux_le_lem_4456 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have h_step_16038 : 0 ≤ N ^ b := rpow_nonneg hN b
  have h_step_29088 : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow h_step_29088.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK h_step_16038, ← rpow_mul hN]

private lemma aux_lem_6634 (m : ℕ) :
    (1 : ℝ) / ((szpiroIndex_2 m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [szpiroIndex_2]
  push_cast
  field_simp
  ring

theorem aux_lem_1995 : auxDef_1761 := by
  intro hInt h_step_31185 K hK m x y hxy h_step_23599
  have hε := aux_lem_6634 m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (szpiroIndex_2 m)) 1 : ℕ) : ℝ) with h_step_46889
  have h_step_46971 : 1 ≤ K' := by
    rw [h_step_46889]
    exact_mod_cast le_max_right _ _
  have aux_sym_1276 : NaturalInequalityAtInternal (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact aux_lem_33332 (hK _) (by rw [h_step_46889]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have aux_sym_3785 : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h_step_7039 := h_step_31185 _ _ hε0 aux_sym_3785 h_step_46971 (hInt _ _ aux_sym_1276) x y hxy h_step_23599
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := aux_le_lem_4456 hM (Nat.cast_nonneg _) ha h_step_7039
  rw [aux_lem_9443 hδ] at h
  refine h.trans ?_
  have aux_sym_5406 : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le h_step_46971 (by exact_mod_cast aux_le_lem_2250 hδ hδ1)
  rw [rpow_natCast] at aux_sym_5406
  rw [auxDef_11543, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right aux_sym_5406 (rpow_nonneg (Nat.cast_nonneg _) _)

end AuxNs3019
