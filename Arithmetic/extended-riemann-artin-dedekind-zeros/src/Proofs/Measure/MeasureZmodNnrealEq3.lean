module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodDist4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs91
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem zmod_eq_lem_74 {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem aux_le_lem_6836 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

private theorem aux_le_lem_3402 {A B C D : aux_sym_1797 → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C + aux_sym_297 D := by
  unfold aux_sym_297
  calc aux_sym_7730.real {o | A o} ≤ aux_sym_7730.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ aux_sym_7730.real ({o | B o} ∪ {o | C o}) + aux_sym_7730.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem finset_card_le_lem_52 {Q q : ℕ} (h_step_3981 : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem le_of_zmod_lem_51 {Q q : ℕ} [NeZero Q] [NeZero q] (h_step_3981 : q ≤ Q) {Z : aux_sym_1797 → ZMod Q × ZMod q}
    (aux_sym_5944 : AuxNs2909 Z) : aux_sym_297 (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := aux_sym_1069.aux_eq_lem_12531 (aux_sym_5944.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, aux_sym_297 (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [aux_sym_1069.aux_eq_lem_4678 (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), aux_sym_5944.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast finset_card_le_lem_52 h_step_3981
  have h_step_43537 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_3981
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem zmod_le_lem_38 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : aux_sym_1797 → ∀ α, ZMod (Q α)} {X : aux_sym_1797 → ∀ α, ZMod (q α)} (hU : AuxNs2909 (aux_sym_352 A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : aux_sym_1797 → σ → ZMod m, AuxNs2909 (aux_sym_352 E E') ∧
      (∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, aux_sym_297 (fun o => E' o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, aux_sym_297 (fun o => E o α + E' o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have aux_sym_2439 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_17208 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_step_31128 : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (aux_sym_2439 α).le
    linarith [hm α]
  have aux_sym_1714 : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, aux_sym_2439 α, h_step_31128 α]
  have h_step_3981 : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, h_step_17208 α, h_step_31128 α]
  have h_step_17631 : ∀ α, m ≤ q α := fun α => by exact_mod_cast aux_sym_1714 α
  have h_step_7345 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_step_3981 α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (aux_sym_2439 α)]; linarith [hm α]
  have h_step_53993 : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (aux_sym_2439 α) (h_step_3981 α)).trans (hbq α)
  obtain ⟨F, F', K, K', aux_sym_3777, hA, hX⟩ :=
    AuxStruct11.zmod_le_lem_30 hU (m := m) (fun α => (h_step_17631 α).trans (h_step_7345 α)) h_step_17631
  obtain ⟨h_step_21389, h_step_13007, hI⟩ := aux_sym_3104.1 aux_sym_3777
  have hP : AuxNs2909 (aux_sym_352 F F') := aux_sym_3104.2 ⟨aux_sym_1069.aux_sym_9113 h_step_21389, aux_sym_1069.aux_sym_9113 h_step_13007,
    hI.mono (aux_sym_1069.aux_sym_10186 F K) (aux_sym_1069.aux_sym_10186 F' K')⟩
  have hw : ∀ α, aux_sym_297 (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have aux_sym_5944 : AuxNs2909 (fun o => (A o α, X o α)) := AuxNs2909.comp hU (aux_lem_30302 g hg)
    refine (le_of_zmod_lem_51 (h_step_7345 α) aux_sym_5944).trans ?_
    rw [div_le_iff₀ (by linarith [h_step_17208 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (aux_le_lem_6836 ?_).trans ((hA α).trans ((h_step_53993 α).trans (by linarith [h_step_31128 α])))
    intro o ho he
    have aux_sym_7719 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (zmod_eq_lem_74 aux_sym_7719).symm
  · refine (aux_le_lem_6836 ?_).trans ((hX α).trans ((hbq α).trans (by linarith [h_step_31128 α])))
    intro o ho he
    have aux_sym_7719 : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (zmod_eq_lem_74 aux_sym_7719).symm
  · refine (aux_le_lem_3402 (B := fun o => aux_sym_1850 (fun o => A o α) o ≠ aux_sym_1850 (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => aux_sym_1850 (fun o => X o α) o ≠ aux_sym_1850 (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have h_step_48525 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (h_step_7345 α))
      have aux_sym_6589 : (zmodDef_292 (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((zmodDef_292 (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [aux_sym_6589, Nat.cast_add, Int.cast_add, zmod_eq_lem_74 h_step_48525, zmod_eq_lem_74 h2']
    · linarith [hA α, hX α, hw α, h_step_53993 α, hbq α, h_step_31128 α]

end aux_sym_10207.aux_sym_142.MeasureZmodNs91
