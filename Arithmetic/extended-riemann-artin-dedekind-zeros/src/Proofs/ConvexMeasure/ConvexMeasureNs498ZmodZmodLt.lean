module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs498
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private def IsZmodZmodLtPred6 (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem zmod_eq_lem_492 {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    IsZmodZmodLtPred6 Q m (a, z) = (a.val : ZMod m) := by
  simp [IsZmodZmodLtPred6, h]

private theorem card_zmod_le_lem (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem card_mem_lem_20 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have artin_galois_eq_lem_8704 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 artin_galois_eq_lem_8704
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem card_zmod_eq_lem_2 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => IsZmodZmodLtPred6 Q m p = c).card = Q := by
  classical
  have artin_galois_eq_lem_8704 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have core_arithmetic_prop_lem_2620 : ∀ a : ZMod Q, (∑ z : ZMod m, if IsZmodZmodLtPred6 Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [IsZmodZmodLtPred6, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [IsZmodZmodLtPred6, hb, hc, ZMod.card]
      · simp [IsZmodZmodLtPred6, hb]
  simp_rw [core_arithmetic_prop_lem_2620]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, card_zmod_le_lem,
    card_mem_lem_20 Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem card_zmod_eq_lem_36 (Q m : ℕ) [NeZero Q] [NeZero m] : CoreArithmeticNs118 (IsZmodZmodLtPred6 Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_zmod_eq_lem_2, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem convex_measure_prop_lem_754 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : CoreArithmeticNs118 f) (hg : CoreArithmeticNs118 g) : CoreArithmeticNs118 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem convex_measure_eq_lem_1394 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, CoreArithmeticNs118 (f α)) :
    CoreArithmeticNs118 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
private theorem convex_measure_le_of_zmod_lem_50 {Q m : ℕ} [NeZero Q] [NeZero m] {V : towerBound → ZMod Q} (hV : MatrixLinearNs1134 V) :
    card_abs_prod_le_lem (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have artin_galois_eq_lem_8704 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [convex_measure_eq_lem_1192 hV (fun x : ZMod Q => Q / m * m ≤ x.val), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
  have hc := card_zmod_le_lem Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
private theorem convex_measure_ne_of_zmod_lem_6 {Q m : ℕ} [NeZero Q] [NeZero m] {V : towerBound → ZMod Q} (hV : MatrixLinearNs1134 V) (Z : towerBound → ZMod m) :
    card_abs_prod_le_lem (fun o => IsZmodZmodLtPred6 Q m (V o, Z o) ≠ matrixLinearDef_666 m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | IsZmodZmodLtPred6 Q m (V o, Z o) ≠ matrixLinearDef_666 m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [zmod_eq_lem_492 _ hb]
    simp [matrixLinearDef_666]
  calc card_abs_prod_le_lem (fun o => IsZmodZmodLtPred6 Q m (V o, Z o) ≠ matrixLinearDef_666 m (fun o' => ((V o').val : ℤ)) o)
      = CoreArithmeticInjNs2.real {o | IsZmodZmodLtPred6 Q m (V o, Z o) ≠ matrixLinearDef_666 m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ CoreArithmeticInjNs2.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := convex_measure_le_of_zmod_lem_50 hV

private theorem card_abs_zmod_ne_lem (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem sum_zmod_le_lem_2 (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have h_step_hyp_6472 : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← h_step_hyp_6472, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
private theorem convex_measure_le_of_zmod_lem_124 {Q q : ℕ} [NeZero Q] [NeZero q] {V : towerBound → ZMod Q × ZMod q} (hV : MatrixLinearNs1134 V) :
    card_abs_prod_le_lem (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_abs_zmod_ne_lem Q x.val)
      _ ≤ q * q := sum_zmod_le_lem_2 q
  rw [convex_measure_eq_lem_1192 hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), ComplexAnalyticNs196.card_abs_prod_le_lem, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem zmod_eq_lem_6 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zmod_ne_lem_54 (m : ℕ) [NeZero m] {A : towerBound → ∀ α, ZMod (Q α)} {X : towerBound → ∀ α, ZMod (q α)}
    (h : MatrixLinearNs1134 fun o => (A o, X o)) :
    MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (A o) (X o)) ∧ ∃ IsPolynomialRingsLePred180 IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m, MatrixLinearNs1134 (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o)) ∧
      (∀ α, card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, card_abs_prod_le_lem (fun o => IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α + IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, h_log_hyp_334⟩ := convex_measure_iff_lem_102.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (IsZmodZmodEqPred20 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl }
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (A o) (X o)) X) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h2
  · obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_29820⟩ := sum_eq_zero_of_submodule_card_lem ((σ → ZMod m) × (σ → ZMod m)) h.1
    let IsPolynomialRingsLePred180 : towerBound → σ → ZMod m := fun o α => IsZmodZmodLtPred6 (Q α) m (A o α, (Z o).1 α)
    let IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m := fun o α => IsZmodZmodLtPred6 (q α) m (X o α, (Z o).2 α)
    have hW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (A o, X o)) Z) := convex_measure_iff_lem_102.2 ⟨h, IsConvexMeasureExistsPred82, h_step_hyp_29820.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hW e
    have hB : CoreArithmeticNs118 (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => IsZmodZmodLtPred6 (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => IsZmodZmodLtPred6 (q α) m (x α))) :=
      convex_measure_prop_lem_754 (convex_measure_eq_lem_1394 fun α => card_zmod_eq_lem_36 (Q α) m)
        (convex_measure_eq_lem_1394 fun α => card_zmod_eq_lem_36 (q α) m)
    have hE : MatrixLinearNs1134 (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o)) := hV.comp hB
    have h_step_hyp_15150 : ∀ α, MatrixLinearNs1134 fun o => A o α := ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).1
    have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := ((convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX).1
    have h_step_hyp_8266 : ∀ α, card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => convex_measure_ne_of_zmod_lem_6 (V := fun o => A o α) (h_step_hyp_15150 α) (fun o => (Z o).1 α)
    have h_step_hyp_42726 : ∀ α, card_abs_prod_le_lem (fun o => IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => convex_measure_ne_of_zmod_lem_6 (V := fun o => X o α) (h_step_hyp_7040 α) (fun o => (Z o).2 α)
    refine ⟨IsPolynomialRingsLePred180, IsArtinGaloisExistsPred496, hE, h_step_hyp_8266, h_step_hyp_42726, fun α => ?_⟩
    have h_step_hyp_26658 : Indep (fun o => A o α) (fun o => X o α) :=
      h_log_hyp_334.mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 A fun a => a α) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 X fun x => x α)
    have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => A o α) (fun o => X o α)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_15150 α, h_step_hyp_7040 α, h_step_hyp_26658⟩
    have hsub : {o | IsPolynomialRingsLePred180 o α + IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [matrixLinearDef_666, IsZmodZmodEqPred20]
      rw [zmod_eq_lem_6 _ _ h3]
      push_cast
      rfl
    calc card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α + IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o)
        = CoreArithmeticInjNs2.real {o | IsPolynomialRingsLePred180 o α + IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ CoreArithmeticInjNs2.real (({o | IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ CoreArithmeticInjNs2.real ({o | IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o}) +
          CoreArithmeticInjNs2.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ CoreArithmeticInjNs2.real {o | IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o} +
          CoreArithmeticInjNs2.real {o | IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o} +
          CoreArithmeticInjNs2.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (h_step_hyp_8266 α) (h_step_hyp_42726 α)) (convex_measure_le_of_zmod_lem_124 hP)

end ArtinDedekindLSeries.Full.ConvexMeasureNs498
