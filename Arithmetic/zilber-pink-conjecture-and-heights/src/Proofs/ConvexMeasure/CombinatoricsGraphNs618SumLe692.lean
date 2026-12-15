module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem sum_le_lem_692 {ι α : Type} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem log_sum_le_of_prime_lem_42 (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) mvpoly_poly_tot_deg_le_lem_206
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by
    exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem log_card_eq_of_abs_lem (ω : ConvexMeasureNs10) {N : Finset ℤ} {s : ℤ} {Hn : ℝ} (h_le_hyp_10888 : 1 ≤ Hn)
    (hN : ∀ v ∈ N, |(v : ℝ)| ≤ Hn) (hs : s ∉ N) (h_exp_le_hyp_142 : |(s : ℝ)| ≤ Hn) :
    ω.ConvexMeasureNs2124 (((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ) fun P =>
      Set.InjOn (fun v : ℤ => (v : ZMod (P : ℕ))) (insert s N : Finset ℤ) := by
  classical
  set M : Finset ℤ := insert s N with hM
  have hMb : ∀ v ∈ M, |(v : ℝ)| ≤ Hn := by
    intro v core_arithmetic_eq_lem_15176
    rw [hM, Finset.mem_insert] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
    exacts [h_exp_le_hyp_142, hN v core_arithmetic_eq_lem_15176]
  have h_card_hyp_14 : (M.card : ℝ) = N.card + 1 := by
    rw [hM, Finset.card_insert_of_notMem hs]
    push_cast
    ring
  let schemes_curves_prop_lem_1272 : ℤ × ℤ → Finset Nat.Primes := fun p => ω.S.filter fun P => (P : ℕ) ∣ (p.1 - p.2).natAbs
  have h_step_hyp_18170 : ∀ p ∈ M.offDiag, ∑ P ∈ schemes_curves_prop_lem_1272 p, ω.w P ≤ Real.log (2 * Hn) / ω.Λ := by
    intro p hp
    obtain ⟨h1, h2, coeff_ne_zero_of_val_lem⟩ := Finset.mem_offDiag.1 hp
    have hm : (p.1 - p.2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have h_abs_hyp_162 : (((p.1 - p.2).natAbs : ℕ) : ℝ) ≤ 2 * Hn := by
      rw [Nat.cast_natAbs]
      push_cast
      have := abs_sub (p.1 : ℝ) (p.2 : ℝ)
      have := hMb _ h1
      have := hMb _ h2
      linarith
    have diff_on_diff_exists_lem_8 := log_sum_le_of_prime_lem_42 (schemes_curves_prop_lem_1272 p) hm fun P hP => (Finset.mem_filter.1 hP).2
    calc ∑ P ∈ schemes_curves_prop_lem_1272 p, ω.w P ≤ ∑ P ∈ schemes_curves_prop_lem_1272 p, Real.log (P : ℕ) / ω.Λ :=
          Finset.sum_le_sum fun P hP => ω.log_card_sum_le_lem_54 P (Finset.mem_filter.1 hP).1
      _ = (∑ P ∈ schemes_curves_prop_lem_1272 p, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
      _ ≤ Real.log (2 * Hn) / ω.Λ := by
          apply div_le_div_of_nonneg_right _ ω.val_fld_550.le
          refine diff_on_diff_exists_lem_8.trans (Real.log_le_log ?_ h_abs_hyp_162)
          exact_mod_cast Nat.pos_of_ne_zero hm
  have hcard : (M.offDiag.card : ℝ) ≤ ((N.card : ℝ) + 1) ^ 2 := by
    rw [← h_card_hyp_14, sq]
    exact_mod_cast (Finset.offDiag_card M).le.trans (Nat.sub_le _ _)
  have hL : 0 ≤ Real.log (2 * Hn) / ω.Λ :=
    div_nonneg (Real.log_nonneg (by linarith)) ω.val_fld_550.le
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := M.offDiag.biUnion schemes_curves_prop_lem_1272) ?_
    fun P _ _ => ω.nonneg P) ?_
  · intro P hP
    simp only [Finset.mem_filter, Set.InjOn, not_forall] at hP
    obtain ⟨h_step_hyp_36616, a, ha, b, hb, hab, coeff_ne_zero_of_val_lem⟩ := hP
    rw [Finset.mem_biUnion]
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, coeff_ne_zero_of_val_lem⟩, Finset.mem_filter.2 ⟨h_step_hyp_36616, ?_⟩⟩
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (P : ℕ)).1 hab.symm
    exact Int.natCast_dvd.1 h
  · calc ∑ P ∈ M.offDiag.biUnion schemes_curves_prop_lem_1272, ω.w P ≤ ∑ p ∈ M.offDiag, ∑ P ∈ schemes_curves_prop_lem_1272 p, ω.w P :=
          sum_le_lem_692 _ _ _ ω.nonneg
      _ ≤ ∑ p ∈ M.offDiag, Real.log (2 * Hn) / ω.Λ := Finset.sum_le_sum h_step_hyp_18170
      _ = (M.offDiag.card : ℝ) * (Real.log (2 * Hn) / ω.Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N.card : ℝ) + 1) ^ 2 * (Real.log (2 * Hn) / ω.Λ) := mul_le_mul_of_nonneg_right hcard hL
      _ = ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Hn) / ω.Λ := by ring

end AnalyticZeroFree
