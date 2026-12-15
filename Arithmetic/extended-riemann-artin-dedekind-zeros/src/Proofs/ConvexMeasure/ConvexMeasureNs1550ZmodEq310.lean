module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsZmod8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1550
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem zmod_eq_lem_310 {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem convex_measure_le_lem_2766 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

private theorem convex_measure_le_lem_1362 {A B C D : towerBound → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C + card_abs_prod_le_lem D := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {o | A o} ≤ CoreArithmeticInjNs2.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ CoreArithmeticInjNs2.real ({o | B o} ∪ {o | C o}) + CoreArithmeticInjNs2.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem card_le_lem_632 {Q q : ℕ} (h_step_hyp_4534 : q ≤ Q) :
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

private theorem convex_measure_le_of_zmod_lem_124 {Q q : ℕ} [NeZero Q] [NeZero q] (h_step_hyp_4534 : q ≤ Q) {Z : towerBound → ZMod Q × ZMod q}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) : card_abs_prod_le_lem (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_4750 (IsConvexMeasureExistsPred82.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, card_abs_prod_le_lem (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), IsConvexMeasureExistsPred82.2, Fintype.card_prod,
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
      (q : ℝ) * q := by exact_mod_cast card_le_lem_632 h_step_hyp_4534
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_4534
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem zmod_ne_lem_88 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : towerBound → ∀ α, ZMod (Q α)} {X : towerBound → ∀ α, ZMod (q α)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : towerBound → σ → ZMod m, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') ∧
      (∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, card_abs_prod_le_lem (fun o => E' o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E o α + E' o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have polynomial_rings_eq_lem_1442 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_ne_zero_hyp_604 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_le_hyp_8702 : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (polynomial_rings_eq_lem_1442 α).le
    linarith [hm α]
  have matrix_linear_iff_lem_194 : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, polynomial_rings_eq_lem_1442 α, h_le_hyp_8702 α]
  have h_step_hyp_4534 : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, h_ne_zero_hyp_604 α, h_le_hyp_8702 α]
  have h_le_hyp_4892 : ∀ α, m ≤ q α := fun α => by exact_mod_cast matrix_linear_iff_lem_194 α
  have h_le_hyp_2002 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_step_hyp_4534 α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (polynomial_rings_eq_lem_1442 α)]; linarith [hm α]
  have h_eq_hyp_9456 : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (polynomial_rings_eq_lem_1442 α) (h_step_hyp_4534 α)).trans (hbq α)
  obtain ⟨F, F', K, K', polynomial_rings_le_lem_644, hA, hX⟩ :=
    MatrixLinearNs30.zmod_exists_lem_58 hU (m := m) (fun α => (h_le_hyp_4892 α).trans (h_le_hyp_2002 α)) h_le_hyp_4892
  obtain ⟨h_step_hyp_24142, h_mem_hyp_1048, hI⟩ := convex_measure_iff_lem_102.1 polynomial_rings_le_lem_644
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F F') := convex_measure_iff_lem_102.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_24142, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_mem_hyp_1048,
    hI.mono (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F K) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 F' K')⟩
  have hw : ∀ α, card_abs_prod_le_lem (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun o => (A o α, X o α)) := MatrixLinearNs1134.comp hU (convex_measure_prop_of_surj_lem_8 g hg)
    refine (convex_measure_le_of_zmod_lem_124 (h_le_hyp_2002 α) IsConvexMeasureExistsPred82).trans ?_
    rw [div_le_iff₀ (by linarith [h_ne_zero_hyp_604 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (convex_measure_le_lem_2766 ?_).trans ((hA α).trans ((h_eq_hyp_9456 α).trans (by linarith [h_le_hyp_8702 α])))
    intro o ho he
    have matrix_linear_eq_zero_lem_1192 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (zmod_eq_lem_310 matrix_linear_eq_zero_lem_1192).symm
  · refine (convex_measure_le_lem_2766 ?_).trans ((hX α).trans ((hbq α).trans (by linarith [h_le_hyp_8702 α])))
    intro o ho he
    have matrix_linear_eq_zero_lem_1192 : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (zmod_eq_lem_310 matrix_linear_eq_zero_lem_1192).symm
  · refine (convex_measure_le_lem_1362 (B := fun o => core_arithmetic_iff_lem_206 (fun o => A o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => core_arithmetic_iff_lem_206 (fun o => X o α) o ≠ core_arithmetic_iff_lem_206 (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have h_eq_hyp_8490 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (h_le_hyp_2002 α))
      have core_arithmetic_eq_lem_15176 : (IsZmodZmodEqPred20 (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((IsZmodZmodEqPred20 (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [core_arithmetic_eq_lem_15176, Nat.cast_add, Int.cast_add, zmod_eq_lem_310 h_eq_hyp_8490, zmod_eq_lem_310 h2']
    · linarith [hA α, hX α, hw α, h_eq_hyp_9456 α, hbq α, h_le_hyp_8702 α]

end ArtinDedekindLSeries.Full.ConvexMeasureNs1550
