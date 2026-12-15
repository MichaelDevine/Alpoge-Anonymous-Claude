import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.CoreArithmetic.CoreArithmeticNs1788PolynomialRingsEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.WittSubspaceNs2
open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem sum_mem_lem_1446 : IsWittSubspaceEqPred662 := by
  intro pl mvpolyPolyDef_182 ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .polynomial_rings_eq_lem_2186 (by fun_prop)
    ((CoreArithmeticNs1788.log_le_lem (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).polynomial_rings_eq_lem_6698
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb polynomialRingsDef_244 h_step_hyp_9860 h_step_hyp_23802 using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_step_hyp_9860 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, polynomialRingsDef_244], by positivity, ?_⟩
  clear eA polynomialRingsDef_244 hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 h_step_hyp_62602 hR
  obtain ⟨S₀, h_eq_hyp_2056, h_nat_deg_hyp_74⟩ := h_step_hyp_23802 s F hd b h_step_hyp_59480.points
  have hν : ∀ l, ∃ κ : WittSubspaceNs18 g J, R l < 2 * g - 2 → IsWittSubspaceExistsPred110 C X g l κ.ν κ.m ∧ κ.combinatorics_graph_le_lem_538 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_eq_hyp_6184⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd log_height_finrank_le_lem_62 h_step_hyp_62602
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, val_iff_lem_8 l + IsSumLtPred F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + IsSumLtPred F + 1) := by
    have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_step_hyp_62602; simpa using h ∅
    have core_arithmetic_le_lem_1694 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_step_hyp_9860 s) (Finset.mem_range.2 (by have := h_step_hyp_59480.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.fin_place_log_lt_lem l).le).trans h_eq_hyp_2056
    have h_val_hyp_172 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + IsSumLtPred F + 1) :=
      mul_le_mul core_arithmetic_le_lem_1694 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_step_hyp_23802
  intro v l t core_arithmetic_eq_lem_15176 ht e
  have ha : WittSubspaceWeightNs2 v l := ⟨core_arithmetic_eq_lem_15176, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := mvpolyPolyDef_182.pole v s r b u
  obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := p2 core_arithmetic_eq_lem_15176 _ (P.prime l).ne_zero (hmo.fin v core_arithmetic_eq_lem_15176 _ (P.prime l) (ha.witt_subspace_lt_lem_6 (P.lt l)))
  have hn := P.fin_place_log_lt_lem l
  have hr := P.log_le_of_fin_place_lem_4 l
  have val_fld_4070 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.matrix_linear_le_lem_42 _).1 (by simpa using abs_sum_le_lem_98 core_arithmetic_eq_lem_15176 N₀.factorial)
  have hN := Real.log_nonpos val_fld_4070.le hN1
  have h_step_hyp_14068 : 0 ≤ R l * val_iff_lem_8 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.witt_subspace_le_lem_304)) (mul_nonneg zero_le_three κ.witt_subspace_le_lem_940)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.matrix_linear_ne_zero_lem_412 l) := by
    rw [e, WittSubspaceNs14.matrix_linear_ne_zero_lem_412, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.nat_deg_exists_lem_2 l) (P.convex_measure_lt_lem_2 l)), mul_comm]
  have all : artin_galois_exists_lem_16 v b u 1 ≤ t * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.matrix_linear_ne_zero_lem_412 l + val_iff_lem_8 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.convex_measure_lt_lem_2 l), up, map_natCast (algebraMap F ArtinGaloisStruct462)] at this
      rw [this, P.fin_place_log_le_lem_2]; congr 1; ring
    have := core_arithmetic_ne_zero_lem_70 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have matrix_linear_mem_lem_1776 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have matrix_linear_ne_zero_lem_38 := mul_nonneg ht.le h_step_hyp_14068
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log val_fld_4070 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases matrix_linear_eq_lem_12938 : l ∈ S₀
  swap
  · have h1 := h_nat_deg_hyp_74 l matrix_linear_eq_lem_12938 v ha
    have h2 := mvpolyPolyDef_182.unit F P s r b u η v l h_step_hyp_59480.points hmo ha h1
    have h3 : artin_galois_exists_lem_16 v b u r ≤ t * P.matrix_linear_ne_zero_lem_412 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [convex_measure_le_lem_54, hπ, (Real.exp_pos _).le]
      · rw [convex_measure_le_lem_54, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_eq_hyp_6184 l (Finset.mem_filter.2 ⟨matrix_linear_eq_lem_12938, c1, c2⟩)
  obtain ⟨h3, h_eq_hyp_9622⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.witt_subspace_eq_lem_4 c2, _, ν l, _, by positivity, h3, h_eq_hyp_9622, ?_⟩
  have h4 : tau_2 v (up q) = t * val_iff_lem_8 l := by
    rw [tau_2, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have core_arithmetic_eq_lem_23628 := mul_nonneg (sub_nonneg.2 (ν l).witt_subspace_le_lem_304) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_dvd_hyp_98 : max (t * P.matrix_linear_ne_zero_lem_412 l) (artin_galois_exists_lem_16 v b u 1 - (ν l).α * (t * val_iff_lem_8 l)) ≤ t * P.matrix_linear_ne_zero_lem_412 l + (1 - (ν l).α) * (t * val_iff_lem_8 l) :=
    max_le (by linarith) (by linarith)
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 hχ
  rw [WittSubspaceNs18.combinatorics_graph_le_lem_538] at h5
  rw [h4]
  linarith

end Arithmetic2.EffectiveForm
