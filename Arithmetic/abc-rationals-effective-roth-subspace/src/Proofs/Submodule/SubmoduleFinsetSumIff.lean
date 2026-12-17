module

public import Proofs.Submodule.SubmoduleZmodFinset
import Foundations.Finset.FinsetSumEq

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs2204

open aux_sym_6343 AuxNs385

variable {k D : ℕ}

private theorem aux_lem_17920 (S : zmodDef k → Prop) [DecidablePred S] {c : zmodDef k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * auxDef_998 ℝ k ξ u) (g : zmodDef k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) = 2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * auxDef_998 ℝ k ξ g) := by
  have hshift : ∑ u, (if S (u + g) then 1 else 0 : ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h : S u <;> by_cases h' : S (u + g) <;> simp [h, h']
  norm_num

private theorem aux_lem_321 (g : Fin D → zmodDef k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, auxDef_998 ℝ k ξ (g p) ≤ D) (S : zmodDef k → Prop)
    [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := aux_decl_324 fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have aux_sym_3165 : (#{u | S u} : ℝ) = 2 ^ k * ∑ ξ, c ξ ^ 2 := by
    have := aux_lem_17920 S hc 0
    simp only [add_zero, ite_true, sum_const_zero, aux_eq_lem_12954 _ (0 : zmodDef k), aux_eq_lem_14217, mul_one] at this
    linarith
  have aux_sym_3898 : ∑ ξ, c ξ ^ 2 * (2 * ∑ p, auxDef_998 ℝ k ξ (g p)) ≤ (∑ ξ, c ξ ^ 2) * D + c 0 ^ 2 * D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ ^ 2 * D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q : ξ = 0
    · simp [q, aux_eq_lem_14217]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum _ _ (2 : ℝ)] at aux_sym_3898
  simp only [aux_lem_17920 S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have := mul_le_mul_of_nonneg_left aux_sym_3898 (mul_pos hN hN).le
  linear_combination this - D * 2 ^ k * aux_sym_3165 + D * (c 0 * 2 ^ k + #{u | S u}) * c0

private theorem iff_of_sum_lem (g : Fin D → zmodDef k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, auxDef_998 ℝ k ξ (g p) ≤ D) (S : zmodDef k → Prop)
    [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : zmodDef k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := aux_lem_321 g hg S
  have h_step_26491 : ∑ p, ∑ u, (if S u ↔ S (u + g p) then (0 : ℝ) else 1) =
      #{p : zmodDef k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have h_step_25190 : #{u | S u} + #{u | ¬ S u} = 2 ^ k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [h_step_26491, show (2 : ℝ) ^ k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast h_step_25190.symm)] at h
  replace h : D * (#{u | S u} * #{u | ¬ S u}) ≤ 2 ^ k * #{p : zmodDef k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have aux_sym_2099 : 2 ^ k * min #{u | S u} #{u | ¬ S u} ≤ 2 * (#{u | S u} * #{u | ¬ S u}) := by
    rw [← h_step_25190]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D aux_sym_2099]

theorem aux_lem_22376 (hD : 0 < D) {g : Fin D → Fin k → aux_sym_4354}
    (hg : ∀ (S : (Fin k → aux_sym_4354) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → aux_sym_4354) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → aux_sym_4354) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → aux_sym_4354) (hu : S u) : S v := by
  classical
  by_contra aux_sym_6589
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1 : 0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2 : 0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))

theorem submodule_iff_lem_7 (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → aux_sym_4354, Submodule.span aux_sym_4354 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → aux_sym_4354) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → aux_sym_4354) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := aux_sym_1281 (k := a * a) a le_rfl
  have aux_sym_4200 := fun S [DecidablePred S] => iff_of_sum_lem g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, aux_sym_4200⟩
  refine aux_lem_22376 (by positivity) aux_sym_4200 (· ∈ Submodule.span aux_sym_4354 (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm

end aux_sym_4249.AuxNs389.AuxNs2204
