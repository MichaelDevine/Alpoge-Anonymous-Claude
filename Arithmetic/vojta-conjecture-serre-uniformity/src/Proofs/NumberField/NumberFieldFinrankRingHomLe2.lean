import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.NumberField.NumberFieldPlaceMvpolyLe7

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module
open aux_sym_4157 (ht)

namespace AuxNs6163

theorem exp_le_of_number_field_finrank_lem_3 {E : Type} [Field E] [NumberField E] {N : ℕ} {h : ℝ} (hd : finrank ℚ E ≤ N)
    (h0 : 0 ≤ h) {x : E} (hx : ht x ≤ h) : Height.mulHeight₁ x ≤ Real.exp (N * h) := by
  rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
  apply Real.exp_le_exp.2
  rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx
  have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) h0
  linarith

theorem exp_le_lem_210 {N k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : k ≤ N + 1) :
    Real.exp (N * h) ^ k ≤ Real.exp ((N + 2) ^ 4 * h) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : k * N ≤ (N + 2) ^ 4 :=
    calc k * N ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (N + 2) ^ 2 := (sq _).symm
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hr : ((k * N : ℕ) : ℝ) ≤ ((N + 2) ^ 4 : ℕ) := by exact_mod_cast hn
  push_cast at hr
  calc (k : ℝ) * (N * h) = (k * N) * h := by ring
    _ ≤ (N + 2) ^ 4 * h := mul_le_mul_of_nonneg_right hr h0

end AuxNs6163

open AuxNs6163 in
theorem aux_lem_7262 : AuxNs6163 := by
  intro E _ _ N h y hd hy h1 hyh
  classical
  have h0 : (0 : ℝ) ≤ h := by linarith
  set R : ℝ := Real.exp (N * h) with h_step_40938
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := fun x hx => exp_le_of_number_field_finrank_lem_3 hd h0 (hyh x hx)
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (aux_sym_5167.V.AuxNs391.AuxNs1765.norm_le_of_number_field_ring_hom_lem_3 x τ).trans (hmul x hx)
  choose aux_sym_8270 h_step_55042 h_step_11808 h_step_23498 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D : ℕ := ∏ x ∈ y, aux_sym_8270 x with h_step_7547
  have hD0 : 0 < D := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (h_step_55042 x)
  have h_step_3064 : (D : ℝ) ≤ R ^ N := by
    rw [h_step_7547, Nat.cast_prod]
    calc ∏ x ∈ y, (aux_sym_8270 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_step_11808 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  refine ⟨D, hD0, ?_, fun x hx => ⟨?_, fun τ => ?_⟩⟩
  ·
    have h_step_19598 : (0 : ℝ) < D := by exact_mod_cast hD0
    rw [← Real.exp_le_exp, Real.exp_log h_step_19598]
    exact h_step_3064.trans (exp_le_lem_210 h0 (by omega))
  ·
    rw [h_step_7547, ← Finset.mul_prod_erase y aux_sym_8270 hx, Nat.cast_mul, mul_comm (aux_sym_8270 x : E), mul_assoc]
    have hi : IsIntegral ℤ (((∏ x' ∈ y.erase x, aux_sym_8270 x' : ℕ) : ℤ) : E) := isIntegral_algebraMap
    push_cast at hi ⊢
    exact hi.mul (h_step_23498 x)
  ·
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    calc (D : ℝ) * ‖τ x‖ ≤ R ^ N * R := mul_le_mul h_step_3064 (hconj x hx τ) (norm_nonneg _) (by positivity)
      _ = R ^ (N + 1) := (pow_succ R N).symm
      _ ≤ Real.exp ((N + 2) ^ 4 * h) := exp_le_lem_210 h0 le_rfl

end aux_sym_5167.V.AuxNs1303
