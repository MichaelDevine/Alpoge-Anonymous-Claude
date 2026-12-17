import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.General.AuxLeLemmas3
import Proofs.NumberField.NumberFieldFinrankRingHomNeZero
import Proofs.Matrix.MatrixDetComplexEq34
import Proofs.Matrix.MatrixComplexExists
import Proofs.Matrix.MatrixComplexDeriv

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype AuxNs4304 AuxNs2315 AuxNs2092.K
open scoped Nat

namespace AuxNs5914

variable {H : ℕ → ℕ} {b n x : ℕ} (h : aux_sym_8606 H)
include h

theorem aux_le_lem_3253 (hx : x ≤ H^[n] b) : aux_decl_676 x ≤ H^[n + 30] b := by
  unfold aux_decl_676
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 h (by decide) (by omega)
    | apply aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_1052 h | apply aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_7868 h
    | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32

theorem aux_le_lem_6197 (hx : x ≤ H^[n] b) : auxDef_629 x ≤ H^[n + 32] b := by
  unfold auxDef_629
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply aux_le_lem_3253 h | apply aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_7868 h
    | apply h.aux_sym_266 | apply h.aux_sym_351

end AuxNs5914

theorem aux_lem_15650 : AuxNs5914 := by
  intro G G' hG hF g M k n A δ _ Φ hM h₄ hk hcov hsize e r hr h_step_37774 τ hτ
  obtain ⟨S, _, X, hA, decay, aux_sym_9646, fibre, -, s, hX⟩ := hF g M k n A δ Φ hM h₄ hk hcov hsize
  have h_step_7816 : M ≠ 0 := by
    have : 0 < aux_sym_5756 g := by
      unfold aux_sym_5756
      positivity
    omega
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  obtain ⟨c, hc, hl⟩ := aux_sym_9646 r hr
  obtain ⟨s', aux_sym_444, h_step_26704, c', d', c₀, -, -, -, hf⟩ := X.reduce s ξ hξ
  obtain ⟨j, hj⟩ := hl s' aux_sym_444 h_step_26704
  have aux_sym_8036 : X.form s' aux_sym_444 j ≠ 0 := norm_pos_iff.1 ((mul_pos hc (Real.exp_pos _)).trans_le hj)
  have hΦ : Φ τ j ≠ 0 := by
    intro z
    have := congrFun hf j
    rw [h₁] at this
    simp only [z, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.smul_apply,
      smul_eq_mul, pow_zero, mul_one] at this
    exact mul_ne_zero (pow_ne_zero _ c₀) aux_sym_8036 this.symm
  refine ⟨fun z => hΦ (congrFun z j), ?_⟩
  rintro L _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 h_step_7816 h₄ hτ
  have hle : 4 ^ g ≤ 4 * k * (4 ^ g * (e + 1)) := by
    have : 1 ≤ 4 * k * (e + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 4 ^ g = 1 * 4 ^ g := (one_mul _).symm
      _ ≤ 4 * k * (e + 1) * 4 ^ g := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have card : Fintype.card (aux_sym_6119 (Fin g) 2) + (4 * k * (4 ^ g * (e + 1)) - 4 ^ g) = 4 * k * (4 ^ g * (e + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have aux_sym_10202 : ((4 ^ g * (e + 1) : ℕ) : ℝ) * (4 * r) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
    push_cast
    linarith
  have key := X.aux_lem_1237 hA (decay χ hχ) (aux_sym_9646 r hr) aux_sym_10202 card L i y 1 (w ^ 4) s ξ hξ κ 1
    ((n : ℂ) ^ 4 * κ' ^ 4) (h₀.trans hy) ((fibre s ξ).trans (funext fun _ => by simp))
    (h₁.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, aux_eq_lem_6215 hτ.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have hC : (auxDef_629 (auxDef_6241 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) ≤
      G' (g + M + k + A + e) := by
    have g₀ := hG.1
    have a₁ : G (g + M + A) ≤ G^[4] (g + M + k + A + e) :=
      g₀.up (i := 1) (g₀.1 (by omega : g + M + A ≤ g + M + k + A + e)) (by norm_num)
    have a₂ : 4 * k ≤ G^[4] (g + M + k + A + e) :=
      g₀.aux_sym_351 (aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 g₀ (by norm_num) (by norm_num))
        ((by omega : k ≤ g + M + k + A + e).trans (g₀.aux_sym_582 3 _))
    have a₃ : 4 ^ g * (e + 1) ≤ G^[4] (g + M + k + A + e) :=
      g₀.aux_sym_351 (g₀.aux_sym_32 (aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 g₀ (by norm_num) (by norm_num))
          ((by omega : g ≤ g + M + k + A + e).trans (g₀.aux_sym_582 2 _)))
        (g₀.aux_sym_266 ((by omega : e ≤ g + M + k + A + e).trans (g₀.aux_sym_582 2 _))
          (aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 g₀ (by norm_num) (by norm_num)))
    have a₄ := aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6266 g₀ a₁ a₂ (Nat.zero_le _) a₃
    exact_mod_cast hG.le (AuxNs5914.aux_le_lem_6197 g₀ a₄) (by norm_num)
  rw [logHeight_pow, Nat.cast_sub hle] at key
  simp only [CharP.cast_eq_zero, zero_mul, add_zero] at key
  push_cast at key
  have d : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have Y := logHeight_nonneg y
  have P : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have u : (1 : ℝ) ≤ e + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  generalize (4 : ℝ) ^ g = E at key P
  generalize (e : ℝ) + 1 = U at key u ⊢
  generalize (auxDef_629 (auxDef_6241 (G (g + M + A)) (4 * k) 0 (4 ^ g * (e + 1))) : ℝ) = C at key hC
  have q : (0 : ℝ) < 4 * E * U := mul_pos (by linarith) (by linarith)
  have v : ((k : ℝ) - 1 / U) * logHeight y * (4 * E * U) = 4 * k * (E * U) * logHeight y - 4 * E * logHeight y := by
    field_simp
  refine le_of_mul_le_mul_right ?_ q
  rw [v]
  have r₁ : C * finrank ℚ L ≤ 4 * E * U * (G' (g + M + k + A + e) * finrank ℚ L) := by
    have : (1 : ℝ) ≤ 4 * E * U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hC d, mul_nonneg (Nat.cast_nonneg (α := ℝ) (G' (g + M + k + A + e))) d]
  nlinarith

end aux_sym_5167.aux_sym_6953.AuxNs6656
