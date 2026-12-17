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
  · subst h
    exact Lagrange.eval_basis_self aux_injective_lem_112.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem poly_le_lem_81 {N : ℕ} (j : Fin N) : (aux_sym_9907 j).natDegree ≤ N := by
  rw [aux_sym_9907, Lagrange.natDegree_basis aux_injective_lem_112.injOn (mem_univ _)]
  simp

theorem coeff_eval_eq_of_poly_lem_18 {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (aux_sym_9907 ρ).coeff k * p.eval (aux_sym_118 ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate aux_injective_lem_112.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, aux_sym_9907]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem coeff_sum_eq_lem_16 {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (aux_sym_9907 ρ).coeff k * aux_sym_118 ρ ^ m = if k = m then 1 else 0 := by
  have := coeff_eval_eq_of_poly_lem_18 (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem aux_le_lem_605 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem le_of_log_lem_70 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine aux_le_lem_605 (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul aux_sym_6035.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end aux_sym_4249.AuxNs2246
