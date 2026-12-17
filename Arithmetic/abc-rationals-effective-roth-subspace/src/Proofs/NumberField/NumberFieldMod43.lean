import Proofs.NumberField.NumberFieldMvpolyPolyLe55
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly139
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation83
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq28
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq27
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq29
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly136
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe64
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly95
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe16
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe17

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167 aux_sym_5167.AuxNs1710
open NumberField AuxNs5932 AuxNs4211

theorem aux_lem_14315 : numberFieldMvpolyFinrankDef_78 :=
  aux_lem_18776 aux_sym_1987 aux_sym_5772
    (aux_lem_19531 aux_lem_22259 aux_sym_4612 (aux_lem_18545 aux_sym_4612) aux_sym_5772 aux_sym_4433)
    aux_lem_5368 aux_decl_360 aux_decl_884

theorem aux_sym_3472 : AuxNs1909 := by
  intro d δ K _ _ i G H hd hG h_step_30144 hH P hP j
  obtain ⟨N, h_step_9379, G', α, β, lam, hD, hS, aux_sym_2202⟩ := aux_lem_14315 δ K i G H hG h_step_30144 hH
  rw [hd] at hS aux_sym_2202
  have hT := aux_decl_587 (28 * δ ^ 9) N d K hd G' α β lam hD
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans h_step_9379
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_8519 : 0 ≤ H := (aux_sym_6339 _).trans (hH 0)
  have hL := log_le_lem_509 K
  have h_step_16014 : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (16 * 10 ^ 7 * d) + 2 * 200 + 2 ≤ 2 * 10 ^ 9 * d := by omega
  have hf : 10 * (31 * 10 ^ 14 * d) + 200 ≤ 4 * 10 ^ 16 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 9 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = f at hT hf
  generalize 4 * 10 ^ 16 * d = f' at hf ⊢
  have h_step_50514 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ h_step_50514 hsize e).trans_eq (pow_mul _ _ _).symm
  have hB := (pow_le_pow_left₀ h_step_50514 hsize f).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS aux_sym_2202
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' aux_sym_2202
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hB h_step_50514
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY hB ⊢
  rcases aux_sym_2202 P hP j with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by linarith) (by linarith) (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX h_step_8519 hL (pow_nonneg h_step_50514 e) hY hB he hf
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity)))
      ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [aux_sym_6339 t]) (by positivity)))

end aux_sym_4781.AuxNs1710
