import Mathlib

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.AuxNs4516

open Polynomial

private theorem norm_card_le_of_complex_lem_15 (m : Multiset ℂ) (f : ℂ → ℂ) {B : ℝ} (h0 : 0 ≤ B)
    (hB : ∀ u ∈ m, ‖f u‖ ≤ B) : ‖(m.map f).prod‖ ≤ B ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    have ha := hB a (Multiset.mem_cons_self a m)
    have hm := ih fun u hu => hB u (Multiset.mem_cons_of_mem hu)
    calc ‖f a‖ * ‖(m.map f).prod‖ ≤ B * B ^ Multiset.card m := mul_le_mul ha hm (norm_nonneg _) h0
      _ = B ^ Multiset.card m * B := by ring

private theorem norm_card_le_of_complex_lem_8 (m : Multiset ℂ) (f : ℂ → ℂ) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hB : ∀ u ∈ m, ρ ≤ ‖f u‖) : ρ ^ Multiset.card m ≤ ‖(m.map f).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    have ha := hB a (Multiset.mem_cons_self a m)
    have hm := ih fun u hu => hB u (Multiset.mem_cons_of_mem hu)
    calc ρ ^ Multiset.card m * ρ = ρ * ρ ^ Multiset.card m := by ring
      _ ≤ ‖f a‖ * ‖(m.map f).prod‖ := mul_le_mul ha hm (pow_nonneg h0 _) (norm_nonneg _)

private theorem prod_eq_of_poly_complex_lem_5 {p : ℂ[X]} (hp : p.Monic) : (p.roots.map fun a => X - C a).prod = p :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree

private theorem eval_prod_eq_of_poly_lem_5 {p : ℂ[X]} (hp : p.Monic) (s : ℂ) :
    p.eval s = (p.roots.map fun a => s - a).prod := by
  conv_lhs => rw [← prod_eq_of_poly_complex_lem_5 hp]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

theorem poly_norm_le_of_complex_lem_15 {p : ℂ[X]} (hp : p.Monic) {R : ℝ} (hR : ∀ u ∈ p.roots, ‖u‖ ≤ R)
    {t : ℂ} (ht : t ∈ p.roots) (s : ℂ) :
    ‖p.eval s‖ ≤ ‖s - t‖ * (‖s‖ + R) ^ (p.natDegree - 1) := by
  classical
  have h_step_12408 : 0 ≤ ‖s‖ + R := add_nonneg (norm_nonneg _) ((norm_nonneg t).trans (hR t ht))
  rw [eval_prod_eq_of_poly_lem_5 hp, ← Multiset.prod_map_erase ht, norm_mul]
  have hcard : Multiset.card (p.roots.erase t) = p.natDegree - 1 := by
    rw [Multiset.card_erase_of_mem ht, IsAlgClosed.card_roots_eq_natDegree, Nat.pred_eq_sub_one]
  rw [← hcard]
  refine mul_le_mul_of_nonneg_left (norm_card_le_of_complex_lem_15 _ _ h_step_12408 fun u hu => ?_) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hR u (Multiset.mem_of_mem_erase hu)))

theorem poly_norm_le_of_complex_lem_6 {p : ℂ[X]} (hp : p.Monic) {R : ℝ} (hR : ∀ u ∈ p.roots, ‖u‖ ≤ R)
    {t t' : ℂ} (ht : t ∈ p.roots) (ht' : t' ∈ p.roots) (aux_sym_8036 : t ≠ t') :
    ‖p.derivative.eval t‖ ≤ ‖t - t'‖ * (2 * R) ^ (p.natDegree - 2) := by
  classical
  have h_step_12408 : 0 ≤ 2 * R := by have := (norm_nonneg t).trans (hR t ht); linarith
  have hd : p.derivative.eval t = ((p.roots.erase t).map fun a => t - a).prod := by
    conv_lhs => rw [← prod_eq_of_poly_complex_lem_5 hp]
    exact eval_multiset_prod_X_sub_C_derivative ht
  have h_step_1439 : t' ∈ p.roots.erase t := (Multiset.mem_erase_of_ne (Ne.symm aux_sym_8036)).2 ht'
  rw [hd, ← Multiset.prod_map_erase h_step_1439, norm_mul]
  have hcard : Multiset.card ((p.roots.erase t).erase t') = p.natDegree - 2 := by
    rw [Multiset.card_erase_of_mem h_step_1439, Multiset.card_erase_of_mem ht,
      IsAlgClosed.card_roots_eq_natDegree]
    simp only [Nat.pred_eq_sub_one]
    omega
  rw [← hcard]
  refine mul_le_mul_of_nonneg_left (norm_card_le_of_complex_lem_15 _ _ h_step_12408 fun u hu => ?_) (norm_nonneg _)
  have hu' : u ∈ p.roots := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)
  calc ‖t - u‖ ≤ ‖t‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add (hR t ht) (hR u hu')
    _ = 2 * R := by ring

theorem norm_lt_of_poly_complex_lem_3 {p : ℂ[X]} (hp : p.Monic) {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ}
    (hs : ‖p.eval s‖ < ρ ^ p.natDegree) : ∃ t ∈ p.roots, ‖s - t‖ < ρ := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have := norm_card_le_of_complex_lem_8 p.roots (fun a => s - a) hρ.le h
  rw [IsAlgClosed.card_roots_eq_natDegree, ← eval_prod_eq_of_poly_lem_5 hp] at this
  linarith

theorem norm_sum_le_of_complex_lem_26 {p : ℂ[X]} (hp : p.Monic) {t : ℂ} (ht : p.IsRoot t) :
    ‖t‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  have hS : 0 ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖t‖ ≤ 1
  · linarith
  replace h1 := not_le.1 h1
  have hd : p.natDegree ≠ 0 := by
    intro h0
    replace h0 := eq_one_of_monic_natDegree_zero hp h0
    have : p.eval t = 0 := ht
    rw [h0, eval_one] at this
    exact one_ne_zero this
  have heval : p.eval t = 0 := ht
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at heval
  have aux_sym_5406 : t ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * t ^ i := by
    linear_combination heval
  have hb : ‖t‖ ^ p.natDegree ≤
      (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖t‖ ^ (p.natDegree - 1) := by
    calc ‖t‖ ^ p.natDegree = ‖t ^ p.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * t ^ i‖ := by rw [aux_sym_5406, norm_neg]
      _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖t‖ ^ (p.natDegree - 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [norm_mul, norm_pow]
          have hi' := Finset.mem_range.1 hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hsplit : ‖t‖ ^ p.natDegree = ‖t‖ * ‖t‖ ^ (p.natDegree - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < ‖t‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
  rw [hsplit] at hb
  have := le_of_mul_le_mul_right hb hpos
  linarith

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.AuxNs4516
