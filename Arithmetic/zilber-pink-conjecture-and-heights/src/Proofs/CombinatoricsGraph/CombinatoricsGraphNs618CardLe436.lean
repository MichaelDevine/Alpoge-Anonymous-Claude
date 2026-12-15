module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem card_le_lem_436 (Ω v w : ℕ) :
    ((Finset.range (Ω * v)).filter fun a => Ω ≤ a % Ω + w).card ≤ w * v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add]
    have h2 : (∑ x ∈ Finset.range Ω, if Ω ≤ (Ω * v + x) % Ω + w then 1 else 0) ≤ w := by
      have hc : ∀ x ∈ Finset.range Ω,
          (if Ω ≤ (Ω * v + x) % Ω + w then 1 else 0) = if Ω ≤ x + w then 1 else 0 := by
        intro x hx
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
      rw [Finset.sum_congr rfl hc, ← Finset.card_filter]
      calc ((Finset.range Ω).filter fun x => Ω ≤ x + w).card ≤ (Finset.Ico (Ω - w) Ω).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx
            simp only [Finset.mem_Ico]
            omega
        _ ≤ w := by simp only [Nat.card_Ico]; omega
    calc _ ≤ w * v + w := Nat.add_le_add ih h2
      _ = w * (v + 1) := by ring

theorem combinatorics_graph_eq_lem_1110 {Ω v a w : ℕ} (ha : a < Ω * v) (h : a % Ω + w < Ω) :
    (a + w) % (Ω * v) / Ω = a / Ω := by
  have h_step_hyp_61992 : 0 < Ω := lt_of_le_of_lt (Nat.zero_le _) h
  have hsplit : a + w = (a % Ω + w) + Ω * (a / Ω) := by
    conv_lhs => rw [← Nat.mod_add_div a Ω]
    ring
  have h1 : (a + w) / Ω = a / Ω := by
    rw [hsplit, Nat.add_mul_div_left _ _ h_step_hyp_61992, Nat.div_eq_of_lt h, zero_add]
  have hq : a / Ω + 1 ≤ v := Nat.div_lt_of_lt_mul ha
  have h2 : a + w < Ω * v := by
    calc a + w = (a % Ω + w) + Ω * (a / Ω) := hsplit
      _ < Ω + Ω * (a / Ω) := Nat.add_lt_add_right h _
      _ = Ω * (a / Ω + 1) := by ring
      _ ≤ Ω * v := Nat.mul_le_mul_left _ hq
  rw [Nat.mod_eq_of_lt h2, h1]

theorem zmod_ne_lem_26 {q Ω v : ℕ} [NeZero q] (hq : q = Ω * v) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {MatrixLinearNs2518 : towerBound → ℤ}
    (hI : Indep X MatrixLinearNs2518) {B : ℝ} (hW : ∀ ω, 0 ≤ MatrixLinearNs2518 ω ∧ (MatrixLinearNs2518 ω : ℝ) < B) :
    card_abs_prod_le_lem (fun ω => ((((mvpolyPolyDef_12 X MatrixLinearNs2518 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) ≤ B / Ω := by
  classical
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := NeZero.ne q
  have abs_sum_le_lem_246 : v ≠ 0 := right_ne_zero_of_mul (by rw [← hq]; exact polynomial_rings_eq_lem_1442)
  have h_card_hyp_132 : ∀ w : ℤ, 0 ≤ w → ((Finset.univ : Finset (ZMod q)).filter fun x =>
      (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v)).card ≤ w.toNat * v := by
    intro w hw
    have hsub : ((Finset.univ : Finset (ZMod q)).filter fun x =>
        (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v)).map
          ⟨ZMod.val, ZMod.val_injective q⟩ ⊆ (Finset.range (Ω * v)).filter fun a => Ω ≤ a % Ω + w.toNat := by
      intro a ha
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨(by rw [← hq]; exact ZMod.val_lt x), ?_⟩
      by_contra hlt
      push_neg at hlt
      apply hx
      have hw' : (w : ZMod q) = ((w.toNat : ℕ) : ZMod q) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hw]
        push_cast
        rfl
      have hxw : (x + (w : ZMod q)).val = (x.val + w.toNat) % q := by
        rw [hw', ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      have key : (x.val + w.toNat) % q / Ω = x.val / Ω := by
        have := combinatorics_graph_eq_lem_1110 (a := x.val) (w := w.toNat) ((by rw [← hq]; exact ZMod.val_lt x)) hlt
        rwa [← hq] at this
      rw [hxw, key]
    exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hsub).trans (card_le_lem_436 Ω v w.toNat))
  obtain ⟨s, hs⟩ := CombinatoricsGraphNs104.sum_mem_lem_1314 hI.2.1
  have hs' : ∀ ω, MatrixLinearNs2518 ω ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B) :=
    fun ω => Finset.mem_filter.mpr ⟨hs ω, hW ω⟩
  have h_step_hyp_52250 : Loc (fun ω => (((X ω + (MatrixLinearNs2518 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) := by
    obtain ⟨I, hXI, h_step_hyp_44304⟩ := ConvexMeasureNs72.CoreArithmeticStruct82 hX.1 hI.2.1
    exact ⟨I, fun x y h => by simp only [hXI h, h_step_hyp_44304 h]⟩
  have step : ∀ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B),
      card_abs_prod_le_lem (fun ω => (((X ω + (MatrixLinearNs2518 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ MatrixLinearNs2518 ω = w) ≤
        B * v / q * card_abs_prod_le_lem (fun ω => MatrixLinearNs2518 ω = w) := by
    intro w hw
    obtain ⟨-, hw0, hwB⟩ := Finset.mem_filter.mp hw
    have hsplit := CombinatoricsGraphNs104.convex_measure_eq_lem_6808 hI (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
      (fun c => c = w)
    have h_integral_hyp_50 : card_abs_prod_le_lem (fun ω => (((X ω + (MatrixLinearNs2518 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        MatrixLinearNs2518 ω = w) = card_abs_prod_le_lem (fun ω => (((X ω + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        MatrixLinearNs2518 ω = w) := by
      apply convex_measure_eq_zero_lem_322
      intro ω
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h2]; exact h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h2]; exact h1, h2⟩
    beta_reduce at hsplit
    rw [h_integral_hyp_50, hsplit]
    apply mul_le_mul_of_nonneg_right _ (convex_measure_le_lem_3616 _)
    have hu := CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hX (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
    beta_reduce at hu
    rw [hu]
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc := h_card_hyp_132 w hw0
    refine le_trans (le_of_eq (by congr)) ((Nat.cast_le.mpr hc).trans ?_)
    have hwr : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
    rw [Nat.cast_mul, hwr]
    exact mul_le_mul_of_nonneg_right hwB.le (Nat.cast_nonneg _)
  calc card_abs_prod_le_lem (fun ω => ((((mvpolyPolyDef_12 X MatrixLinearNs2518 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v))
      = ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), card_abs_prod_le_lem (fun ω =>
          (((X ω + (MatrixLinearNs2518 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ MatrixLinearNs2518 ω = w) :=
        ConvexMeasureNs72.sum_mem_lem_1402 h_step_hyp_52250 hI.2.1 hs'
    _ ≤ ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), B * v / q * card_abs_prod_le_lem (fun ω => MatrixLinearNs2518 ω = w) :=
        Finset.sum_le_sum step
    _ = B * v / q := by rw [← Finset.mul_sum, CombinatoricsGraphNs104.sum_mem_lem_1544 hI.2.1 hs', mul_one]
    _ = B / Ω := by
        rw [hq, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr abs_sum_le_lem_246)]

end AnalyticZeroFree
