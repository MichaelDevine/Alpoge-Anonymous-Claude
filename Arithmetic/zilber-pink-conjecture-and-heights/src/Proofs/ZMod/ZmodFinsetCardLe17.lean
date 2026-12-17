module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem finset_card_le_lem_36 (Ω v w : ℕ) :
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

theorem aux_eq_lem_3411 {Ω v a w : ℕ} (ha : a < Ω * v) (h : a % Ω + w < Ω) :
    (a + w) % (Ω * v) / Ω = a / Ω := by
  have h_step_54887 : 0 < Ω := lt_of_le_of_lt (Nat.zero_le _) h
  have hsplit : a + w = (a % Ω + w) + Ω * (a / Ω) := by
    conv_lhs => rw [← Nat.mod_add_div a Ω]
    ring
  have h1 : (a + w) / Ω = a / Ω := by
    rw [hsplit, Nat.add_mul_div_left _ _ h_step_54887, Nat.div_eq_of_lt h, zero_add]
  have hq : a / Ω + 1 ≤ v := Nat.div_lt_of_lt_mul ha
  have h2 : a + w < Ω * v := by
    calc a + w = (a % Ω + w) + Ω * (a / Ω) := hsplit
      _ < Ω + Ω * (a / Ω) := Nat.add_lt_add_right h _
      _ = Ω * (a / Ω + 1) := by ring
      _ ≤ Ω * v := Nat.mul_le_mul_left _ hq
  rw [Nat.mod_eq_of_lt h2, h1]

theorem zmod_le_lem_14 {q Ω v : ℕ} [NeZero q] (hq : q = Ω * v) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {aux_sym_9454 : aux_sym_1797 → ℤ}
    (hI : Indep X aux_sym_9454) {B : ℝ} (hW : ∀ ω, 0 ≤ aux_sym_9454 ω ∧ (aux_sym_9454 ω : ℝ) < B) :
    aux_sym_297 (fun ω => ((((aux_sym_76 X aux_sym_9454 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) ≤ B / Ω := by
  classical
  have aux_sym_2439 : q ≠ 0 := NeZero.ne q
  have aux_sym_10642 : v ≠ 0 := right_ne_zero_of_mul (by rw [← hq]; exact aux_sym_2439)
  have h_step_40890 : ∀ w : ℤ, 0 ≤ w → ((Finset.univ : Finset (ZMod q)).filter fun x =>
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
        have := aux_eq_lem_3411 (a := x.val) (w := w.toNat) ((by rw [← hq]; exact ZMod.val_lt x)) hlt
        rwa [← hq] at this
      rw [hxw, key]
    exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hsub).trans (finset_card_le_lem_36 Ω v w.toNat))
  obtain ⟨s, hs⟩ := aux_sym_1069.aux_sym_7059 hI.2.1
  have hs' : ∀ ω, aux_sym_9454 ω ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B) :=
    fun ω => Finset.mem_filter.mpr ⟨hs ω, hW ω⟩
  have h_step_46249 : Loc (fun ω => (((X ω + (aux_sym_9454 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) := by
    obtain ⟨I, hXI, h_step_39144⟩ := AuxNs325.aux_lem_6477 hX.1 hI.2.1
    exact ⟨I, fun x y h => by simp only [hXI h, h_step_39144 h]⟩
  have step : ∀ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B),
      aux_sym_297 (fun ω => (((X ω + (aux_sym_9454 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ aux_sym_9454 ω = w) ≤
        B * v / q * aux_sym_297 (fun ω => aux_sym_9454 ω = w) := by
    intro w hw
    obtain ⟨-, hw0, hwB⟩ := Finset.mem_filter.mp hw
    have hsplit := aux_sym_1069.aux_eq_lem_14729 hI (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
      (fun c => c = w)
    have h_step_54194 : aux_sym_297 (fun ω => (((X ω + (aux_sym_9454 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        aux_sym_9454 ω = w) = aux_sym_297 (fun ω => (((X ω + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        aux_sym_9454 ω = w) := by
      apply aux_eq_lem_4678
      intro ω
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h2]; exact h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h2]; exact h1, h2⟩
    beta_reduce at hsplit
    rw [h_step_54194, hsplit]
    apply mul_le_mul_of_nonneg_right _ (aux_sym_9130 _)
    have hu := aux_sym_1069.aux_eq_lem_2616 hX (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
    beta_reduce at hu
    rw [hu]
    unfold aux_sym_10343.aux_sym_297
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc := h_step_40890 w hw0
    refine le_trans (le_of_eq (by congr)) ((Nat.cast_le.mpr hc).trans ?_)
    have hwr : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
    rw [Nat.cast_mul, hwr]
    exact mul_le_mul_of_nonneg_right hwB.le (Nat.cast_nonneg _)
  calc aux_sym_297 (fun ω => ((((aux_sym_76 X aux_sym_9454 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v))
      = ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), aux_sym_297 (fun ω =>
          (((X ω + (aux_sym_9454 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ aux_sym_9454 ω = w) :=
        AuxNs325.sum_eq_of_finset_lem_107 h_step_46249 hI.2.1 hs'
    _ ≤ ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), B * v / q * aux_sym_297 (fun ω => aux_sym_9454 ω = w) :=
        Finset.sum_le_sum step
    _ = B * v / q := by rw [← Finset.mul_sum, aux_sym_1069.sum_eq_lem_669 hI.2.1 hs', mul_one]
    _ = B / Ω := by
        rw [hq, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr aux_sym_10642)]

end aux_sym_9833
