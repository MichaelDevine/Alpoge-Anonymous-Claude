import Proofs.NumberField.NumberFieldPlaceMvpoly38

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108 NumberField Module
open aux_sym_4157 (ht)

private theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold aux_sym_7889
  positivity

private theorem aux_sym_5700 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ aux_decl_136 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold aux_decl_136
  linarith

private theorem aux_le_lem_6403 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ aux_sym_6031 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = aux_sym_6031 0 b := by simp only [aux_sym_6031]; ring

private theorem aux_le_lem_5761 (hF : auxDef_8382) (b : ℕ) : aux_sym_6031 0 b ≤ aux_sym_217 0 2 b := by
  have h := ((hF 0).2.2 (aux_sym_6031 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem aux_le_lem_9555 (hF : auxDef_8382) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ aux_sym_217 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ aux_sym_6031 0 g := aux_le_lem_6403 g
    _ ≤ aux_sym_217 0 2 g := aux_le_lem_5761 hF g

theorem aux_lem_13095 : auxDef_7511 := by
  intro hF F _ _ K W g γ _ c J hK hW aux_sym_5952
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (aux_sym_217 0 2 g : ℝ) := by
    exact_mod_cast aux_le_lem_9555 hF hK hW
  have he := le_of_number_field_lem_18 F
  have hh := aux_sym_5700 c
  have hL : (0 : ℝ) ≤ (aux_sym_217 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * aux_sym_7889 F
      ≤ (aux_sym_217 0 2 g : ℝ) * aux_sym_7889 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (aux_sym_217 0 2 g : ℝ) * (aux_decl_136 c + aux_sym_7889 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := aux_sym_5952

end aux_sym_5167.AuxNs1036
