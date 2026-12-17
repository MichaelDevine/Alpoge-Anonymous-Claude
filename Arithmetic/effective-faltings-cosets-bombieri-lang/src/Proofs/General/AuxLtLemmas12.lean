module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs5518
open aux_sym_5167.V.aux_sym_7037

variable {G : ℕ → ℕ}

theorem aux_lt_lem_1121 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_1121 hG _).le

theorem aux_lem_192 (hG : aux_sym_8606 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem aux_le_lem_9459 (hG : aux_sym_8606 G) (b i : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := aux_lt_lem_1121 hG (G^[i] b)
    omega

theorem aux_le_lem_43 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (aux_le_lem_5421 hG b hij).trans (aux_lem_192 hG j hb)

theorem aux_le_lem_5683 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']; exact hG.2 _
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  have hsq : (G^[i] b + 2) ^ 2 = G^[i] b * G^[i] b + 4 * G^[i] b + 4 := by ring
  constructor <;> omega

theorem aux_le_lem_10398 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := aux_sym_5952.2 b
  simp only [Function.iterate_one, aux_sym_1727] at h
  refine le_trans (aux_le_lem_5421 aux_sym_5952.1 b ?_) h
  have := aux_le_lem_9459 aux_sym_5952.1 b 99
  omega

theorem aux_le_lem_1514 {N C a b A B e q h β H Δ d : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hH : 0 ≤ H) (hΔ : 1 ≤ Δ) (hd : 0 ≤ d) (he : 0 < e) (hq : 0 < q)
    (h_step_48168 : N * e ≤ q) (h1 : N * a + C ≤ A) (h2 : C * d + N * b ≤ B) :
    C * (d + H) + N * (1 / q * h + a * (β + H) + b * Δ) ≤ 1 / e * h + A * (β + H) + B * Δ := by
  have h_step_43002 : N * (1 / q * h) ≤ 1 / e * h := by
    rw [show N * (1 / q * h) = N * h / q by ring, show 1 / e * h = h / e by ring, div_le_div_iff₀ hq he]
    nlinarith [mul_nonneg hh (sub_nonneg.2 h_step_48168)]
  have hA : (N * a + C) * (β + H) ≤ A * (β + H) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hB : (C * d + N * b) * Δ ≤ B * Δ := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_step_41877 : C * d ≤ C * d * Δ := le_mul_of_one_le_right (mul_nonneg hC hd) hΔ
  have h_step_51924 : 0 ≤ C * β := mul_nonneg hC hβ
  nlinarith

end AuxNs5518
end AuxNs3019.AuxNs3294
