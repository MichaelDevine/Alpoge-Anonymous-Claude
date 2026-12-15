module

public import Proofs.TensorLiouville.PlaquetteModelsMatrixLinearNs1124
import Foundations.TensorSpectrum.MatrixLinearEq

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander

open TensorSpectrum PlaquetteModels

variable {k D : ℕ}

private theorem core_arithmetic_exists_lem_748 (S : BitHypercube k → Prop) [DecidablePred S] {c : BitHypercube k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ u) (g : BitHypercube k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * walshHadamardMatrix ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem combinatorics_graph_eq_lem_28 (g : Fin D → BitHypercube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshHadamardMatrix ℝ k ξ (g p) ≤ D) (S : BitHypercube k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := card_prod_ne_zero_lem fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have val_fld_1802 : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := core_arithmetic_exists_lem_748 S hc 0
    simp only [add_zero, ite_true, sum_const_zero, core_arithmetic_eq_lem_20110 _ (0 : BitHypercube k), sum_exists_lem_300, mul_one] at this
    linarith
  have val_fld_2332 : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, walshHadamardMatrix ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, sum_exists_lem_300]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at val_fld_2332
  simp only [core_arithmetic_exists_lem_748 S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left val_fld_2332 (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * val_fld_1802 + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem abs_iff_of_sum_lem (g : Fin D → BitHypercube k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, walshHadamardMatrix ℝ k ξ (g p) ≤ D) (S : BitHypercube k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : BitHypercube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := combinatorics_graph_eq_lem_28 g hg S
  have h_eq_hyp_4572 : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : BitHypercube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have h_le_hyp_7034 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [h_eq_hyp_4572, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast h_le_hyp_7034.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : BitHypercube k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have artin_galois_exists_of_submodule_matrix_lem : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← h_le_hyp_7034]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D artin_galois_exists_of_submodule_matrix_lem]

theorem matrix_linear_prop_of_abs_lem_22 (hD : 0 < D) {g : Fin D → Fin k → MatrixLinearNs1124}
    (hg : ∀ (S : (Fin k → MatrixLinearNs1124) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → MatrixLinearNs1124) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → MatrixLinearNs1124) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → MatrixLinearNs1124) (hu : S u) : S v := by
  classical
  by_contra core_arithmetic_eq_lem_15176
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem submodule_abs_iff_lem (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → MatrixLinearNs1124, Submodule.span MatrixLinearNs1124 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → MatrixLinearNs1124) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → MatrixLinearNs1124) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := complex_analytic_eq_lem_98 (k := a * a) a le_rfl
  have matrix_linear_eq_lem_5150 := fun S [DecidablePred S] => abs_iff_of_sum_lem g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, matrix_linear_eq_lem_5150⟩
  refine matrix_linear_prop_of_abs_lem_22 (by positivity) matrix_linear_eq_lem_5150 (· ∈ Submodule.span MatrixLinearNs1124 (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end PlacedTensorLiouville.ExpanderPlaquetteDuality.WalshCayleyExpander
