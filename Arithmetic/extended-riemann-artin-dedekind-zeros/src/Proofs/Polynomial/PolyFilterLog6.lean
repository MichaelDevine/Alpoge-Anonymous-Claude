module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace aux_sym_4249.AuxNs2246

def aux_sym_118 {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem aux_injective_lem_112 {N : ℕ} : Function.Injective (aux_sym_118 (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def aux_sym_9907 {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ aux_sym_118 j

theorem eval_eq_lem_98 {N : ℕ} (j k : Fin N) : (aux_sym_9907 j).eval (aux_sym_118 k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self aux_injective_lem_112.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne h (mem_univ k)

theorem poly_le_lem_81 {N : ℕ} (j : Fin N) : (aux_sym_9907 j).natDegree ≤ N := by
  rw [aux_sym_9907, Lagrange.natDegree_basis aux_injective_lem_112.injOn (mem_univ j)]
  simp

theorem coeff_eval_eq_of_poly_lem_18 {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (aux_sym_9907 ρ).coeff k * p.eval (aux_sym_118 ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate aux_injective_lem_112.injOn hd]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun ρ _ => (coeff_C_mul _).trans (mul_comm _ _)

theorem coeff_sum_eq_lem_16 {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (aux_sym_9907 ρ).coeff k * aux_sym_118 ρ ^ m = if k = m then 1 else 0 := by
  simpa [coeff_X_pow] using
    (coeff_eval_eq_of_poly_lem_18 (X ^ m : ℚ[X]) (by rwa [natDegree_X_pow]) k).symm

theorem aux_le_lem_605 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hab))] at hn
  nlinarith [h n]

theorem le_of_log_lem_70 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  have h_step_21301 : 0 ≤ G * D := mul_nonneg hG D.cast_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, h_step_47612⟩ : ∃ δ > 0, G * D * δ ≤ η :=
    ⟨η / (G * D + 1), div_pos hη (by linarith), by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith⟩
  have key : ∀ n : ℕ, n * a ≤ n * (b + G * D * δ) + G * (δ - Real.log δ) := by
    intro n
    have hl := Real.log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [Real.log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [aux_le_lem_605 key]

end aux_sym_4249.AuxNs2246
