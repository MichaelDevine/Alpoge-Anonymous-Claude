import Proofs.NumberField.NumberFieldPlaceMvpoly96

open scoped BigOperators
namespace aux_sym_5167.Flat.AuxNs21.AuxNs2294

theorem aux_le_lem_3635 (r : ℕ) (hr : 1 ≤ r) : 100 * ((aux_decl_196 r : ℝ) * (r ^ 2 + 2)) ≤ (auxDef_10076 r : ℝ) ^ 3 := by
  have h₁ : 100 * (aux_decl_196 r * (r ^ 2 + 2)) ≤ 50 * aux_decl_196 r * auxDef_11620 r := by
    rw [show 100 * (aux_decl_196 r * (r ^ 2 + 2)) = 50 * aux_decl_196 r * (2 * (r ^ 2 + 2)) by ring]
    refine Nat.mul_le_mul_left _ ?_
    unfold auxDef_11620
    nlinarith [Nat.zero_le r, Nat.zero_le (r ^ 2), Nat.zero_le (r ^ 3)]
  exact_mod_cast (h₁.trans (aux_lem_621 r hr)).trans (Nat.le_self_pow three_ne_zero _)

theorem sum_le_of_finset_lem_106 {α β : Type} [Fintype β] (S : Finset α) {up N δ mass : α → ℝ} {mult V o : β → ℝ} {T r d θ R K : ℝ}
    (h_step_42243 : ∀ v, 0 ≤ mass v) (h_step_5457 : ∀ v, 0 ≤ mult v) (ho : ∀ v, 0 ≤ o v)
    (aux_sym_10764 : ∀ v ∈ S, up v ≤ 16 * T * (r ^ 2 + 2) * (N v + δ v)) (hV : ∀ v, |V v| ≤ (8 * T + 3) * o v + (46 * T + 20) * r)
    (hm : ∑ v, mult v = d) (hN : ∑ v ∈ S, N v * mass v + ∑ v, mult v * o v ≤ d * (3 * θ))
    (hδ : ∑ v ∈ S, δ v * mass v ≤ d * R) (hR : R ≤ θ) (hθ : 4 * r ≤ θ) (hT : 1 ≤ T) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hK : 100 * (T * (r ^ 2 + 2)) ≤ K) : ∑ v ∈ S, up v * mass v + ∑ v, mult v * |V v| ≤ d * (K * θ) := by
  have hc : T ≤ T * (r ^ 2 + 2) := le_mul_of_one_le_right (by linarith) (by nlinarith)
  rw [mul_assoc 16 T] at aux_sym_10764
  generalize T * (r ^ 2 + 2) = c at *
  have h₁ : ∑ v ∈ S, up v * mass v ≤ 16 * c * (∑ v ∈ S, N v * mass v + ∑ v ∈ S, δ v * mass v) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v aux_sym_6589 => by nlinarith [mul_le_mul_of_nonneg_right (aux_sym_10764 v aux_sym_6589) (h_step_42243 v)]
  have h₂ : ∑ v, mult v * |V v| ≤ 16 * c * ∑ v, mult v * o v + 17 * c * θ * d := by
    rw [← hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have : |V v| ≤ 16 * c * o v + 17 * c * θ := by
      nlinarith [hV v, mul_le_mul_of_nonneg_right (show 8 * T + 3 ≤ 16 * c by linarith) (ho v),
        mul_le_mul_of_nonneg_right (show 46 * T + 20 ≤ 68 * c by linarith) hr,
        mul_le_mul_of_nonneg_left hθ (show 0 ≤ c by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this (h_step_5457 v)]
  have h₃ : 0 ≤ d * θ := mul_nonneg hd (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left hR hd)) (show 0 ≤ c by linarith),
    mul_le_mul_of_nonneg_right hK h₃, mul_nonneg (show 0 ≤ c by linarith) h₃]

end aux_sym_5167.Flat.AuxNs21.AuxNs2294
