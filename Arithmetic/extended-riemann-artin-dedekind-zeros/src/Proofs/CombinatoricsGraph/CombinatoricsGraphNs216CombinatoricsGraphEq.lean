module

public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphPred4

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CombinatoricsGraphNs216
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q val_fld_1148 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem combinatorics_graph_eq_lem_2978 {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem combinatorics_graph_le_lem_810 {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem combinatorics_graph_eq_of_zmod_lem_10 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem combinatorics_graph_eq_of_zmod_lem_142 {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := combinatorics_graph_eq_of_zmod_lem_10 (lt_of_lt_of_le (combinatorics_graph_le_lem_810 a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (combinatorics_graph_le_lem_810 a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := combinatorics_graph_eq_lem_2978 hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem combinatorics_graph_eq_lem_5946 (X : towerBound → ∀ α, convexMeasureDef_696 D (q α)) (Rx : towerBound → ∀ α, Γ α)
    (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)) (V₀ : towerBound → ∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) (H : towerBound → ∀ _ : ι, convexMeasureDef_696 D h)
    (Lt : towerBound → ∀ α, convexMeasureDef_696 D (n α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred8 (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, Γ α)) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × ((∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) ×
      ((∀ _ : ι, convexMeasureDef_696 D h) × (∀ α, convexMeasureDef_696 D (n α))))) × (∀ α, convexMeasureDef_696 D (n α))) →
      (∀ α, convexMeasureDef_696 D (q α) × convexMeasureDef_696 D (h * n α)) × ((∀ α, Γ α) × ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) ×
        ((∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) × (∀ α, convexMeasureDef_696 D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, polynomial_rings_eq_lem_2610, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_hyp_30788, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_eq_hyp_9068, hy⟩ := he
      subst hr hu h_eq_hyp_9068 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have polynomial_rings_le_lem_1506 : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          combinatorics_graph_eq_of_zmod_lem_142 le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (polynomial_rings_le_lem_1506 j).1, funext fun j => (polynomial_rings_le_lem_1506 j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_step_hyp_32114 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_step_hyp_32114 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

theorem zmod_eq_lem_218 {U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)} {V₀ : towerBound → ∀ _ : ι, convexMeasureDef_696 D (h ^ 2)}
    {H : towerBound → ∀ _ : ι, convexMeasureDef_696 D h} {Lt : towerBound → ∀ α, convexMeasureDef_696 D (n α)} (hG : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt)))) :
    MatrixLinearNs1134 fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × ((∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) × ((∀ _ : ι, convexMeasureDef_696 D h) ×
      (∀ α, convexMeasureDef_696 D (n α))))) → (∀ α, convexMeasureDef_696 D (n α * h ^ 2)) × ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × (∀ _ : ι, convexMeasureDef_696 D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_step_hyp_32114⟩ := he
      subst hu h_step_hyp_32114
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := combinatorics_graph_eq_of_zmod_lem_142 (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hG (Equiv.ofBijective f hf))

end AnalyticZeroFree.Field.CombinatoricsGraphNs216
