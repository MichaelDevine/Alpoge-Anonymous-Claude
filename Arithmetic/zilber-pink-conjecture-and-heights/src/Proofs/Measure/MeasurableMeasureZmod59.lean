module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {m : ℕ} [NeZero m]

theorem AuxNs2068.mono {τ τ' : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) (hτ : τ ≤ τ') : AuxNs2068 τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem AuxNs2068.aux_sym_4795 {τ : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) : AuxNs2909 E :=
  h.1

theorem AuxNs2068.aux_lem_22193 {τ τ' : ℝ} {E E' : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) (h' : AuxNs2068 τ' E' V) :
    aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ aux_sym_4713 m V ω} ∪ {ω | E' ω ≠ aux_sym_4713 m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc aux_sym_297 (fun ω => E ω ≠ E' ω) = aux_sym_7730.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ aux_sym_7730.real ({ω | E ω ≠ aux_sym_4713 m V ω} ∪ {ω | E' ω ≠ aux_sym_4713 m V ω}) := measureReal_mono hsub
    _ ≤ aux_sym_7730.real {ω | E ω ≠ aux_sym_4713 m V ω} + aux_sym_7730.real {ω | E' ω ≠ aux_sym_4713 m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem aux_lem_4050 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2068 ((m : ℝ) / q) E (aux_sym_1850 X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, aux_sym_5944, h_step_24688⟩ := aux_lem_9289 (ZMod m) hX.1
  have hXZ : Indep X Z := h_step_24688.symm
  set k := q / m with hk
  have aux_sym_9143 : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : aux_sym_1797 → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have h_step_21567 : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_step_40890 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 aux_sym_9143
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have h_step_36702 : aux_sym_297 (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [aux_eq_lem_2616 hX B, aux_sym_10343.aux_sym_297, ZMod.card]
    congr 2
    convert h_step_21567
  have h_step_54838 : ∀ c : ZMod m, aux_sym_297 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [aux_eq_lem_2616 hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), aux_sym_10343.aux_sym_297, ZMod.card]
    congr 2
    convert h_step_40890 c
  have hloc : Loc E := (hX.1.aux_sym_352 aux_sym_5944.1).aux_decl_1006 fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      measurable_lem_141 (hX.1.aux_decl_1006 (aux_lem_24822 X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := aux_eq_lem_14729 hXZ B (fun z => z = c)
    have hZc := aux_sym_5944.2 c
    calc aux_sym_297 (fun ω => E ω = c) = aux_sym_7730.real {ω | E ω = c} := rfl
      _ = aux_sym_7730.real {ω | B (X ω) ∧ Z ω = c} + aux_sym_7730.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = aux_sym_297 (fun ω => B (X ω)) * aux_sym_297 (fun ω => Z ω = c) +
          aux_sym_297 (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [h_step_36702, hZc, h_step_54838 c, ZMod.card, Nat.cast_sub aux_sym_9143, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', aux_sym_4713, aux_sym_1850, Int.cast_natCast]
    calc aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω) = aux_sym_7730.real {ω | E ω ≠ aux_sym_4713 m (aux_sym_1850 X) ω} := rfl
      _ ≤ aux_sym_7730.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := h_step_36702
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end aux_sym_9833
