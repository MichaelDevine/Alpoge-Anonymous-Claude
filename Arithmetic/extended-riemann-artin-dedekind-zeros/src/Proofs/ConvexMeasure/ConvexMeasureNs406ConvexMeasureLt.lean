module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs498ZmodZmodLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs406
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.Full
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem convex_measure_lt_of_zmod_lem_8 {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem convex_measure_eq_of_zmod_lem_506 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((convex_measure_lt_of_zmod_lem_8 _ _).trans_le (Nat.div_mul_le_self N m))
private theorem card_zmod_le_lem_34 (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem card_zmod_le_lem_52 (N m : ℕ) [NeZero N] [NeZero m] : CoreArithmeticNs118 (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have core_arithmetic_eq_lem_15176 : v = c := by
            by_cases core_arithmetic_eq_lem_15176 : N / m * m ≤ v.val
            · simpa [mk, core_arithmetic_eq_lem_15176] using hp
            · exfalso
              have h1 := convex_measure_eq_of_zmod_lem_506 (p := (e, t, v)) core_arithmetic_eq_lem_15176
              rw [hp] at h1
              have := convex_measure_lt_of_zmod_lem_8 (N := N) e t
              simp only at h1
              omega
          subst core_arithmetic_eq_lem_15176
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have polynomial_rings_eq_lem_148 : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have log_height_le_lem_26 : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  polynomial_rings_eq_lem_148
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro core_arithmetic_eq_lem_15176
          have := p.2
          simp only [mk, core_arithmetic_eq_lem_15176, ite_true] at this
          exact hc (this ▸ core_arithmetic_eq_lem_15176)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, log_height_le_lem_26⟩, v.1), by
          have h1 := convex_measure_eq_of_zmod_lem_506 (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, log_height_le_lem_26⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have core_arithmetic_eq_lem_15176 : ¬ N / m * m ≤ v.val := by
            intro core_arithmetic_eq_lem_15176
            simp only [mk, core_arithmetic_eq_lem_15176, ite_true] at hp
            exact hc (hp ▸ core_arithmetic_eq_lem_15176)
          have h1 := convex_measure_eq_of_zmod_lem_506 (p := (e,      t, v)) core_arithmetic_eq_lem_15176
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have absDef_164 : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have h_step_hyp_42908 : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext h_step_hyp_42908) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [absDef_164, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_zmod_le_lem_34]
    ring
private theorem convex_measure_le_of_zmod_lem_154 {N m : ℕ} [NeZero N] [NeZero m] {V : towerBound → ZMod N} (hV : MatrixLinearNs1134 V) :
    card_abs_prod_le_lem (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [convex_measure_eq_lem_1192 hV (fun x : ZMod N => N / m * m ≤ x.val), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := card_zmod_le_lem_34 N m
      rw [Fintype.card_subtype] at h3
      exact h3
    rw [h2, Finset.card_univ, ZMod.card] at h1
    omega
  calc _ = ((N - N / m * m : ℕ) : ℝ) / N := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast hrm.le
private theorem card_zmod_le_lem_12 (N : ℕ) [NeZero N] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => N - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective N (by omega)
    _ = x := Finset.card_range x
private theorem sum_zmod_le_lem (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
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
private theorem convex_measure_le_of_zmod_lem_32 {Q q : ℕ} [NeZero Q] [NeZero q] {V : towerBound → ZMod Q × ZMod q} (hV : MatrixLinearNs1134 V) :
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_zmod_le_lem_12 Q x.val)
      _ ≤ q * q := sum_zmod_le_lem q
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
private theorem zmod_eq_lem_814 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem convex_measure_prop_lem_1580 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : CoreArithmeticNs118 f) (hg : CoreArithmeticNs118 g) : CoreArithmeticNs118 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem convex_measure_eq_lem_4684 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, CoreArithmeticNs118 (f α)) :
    CoreArithmeticNs118 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem core_arithmetic_eq_lem_23552 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    (f : ∀ α, Γ α → Δ α) : CombinatoricsGraphNs454 fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := h.disjoint_exists_lem_48
  have h1 : CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (fun o => f α (Z α o)) :=
    convex_measure_prop_of_disjoint_lem_26 (fun α => convex_measure_prop_lem_664 (h_lin_indep_not_hyp α) (convex_measure_exists_lem_434 _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.convex_measure_eq_lem_7476 (h.1 α) (convex_measure_exists_lem_434 _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.convex_measure_eq_lem_7476 (Loc.coreArithmeticDef_34 h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, convex_measure_eq_lem_1760 g (fun o => f α (Z α o)) ω = c α) =
      convex_measure_eq_lem_1760 g (fun o => ∀ α, f α (Z α o) = c α) from rfl, convex_measure_eq_lem_3330 g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.convex_measure_eq_lem_7476 (hL α) fun o o' ho => by rw [ho]
  exact convex_measure_eq_lem_3330 g hA'
private theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho
private theorem zmod_eq_lem_970 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [convex_measure_eq_of_zmod_lem_506 h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem zmod_exists_lem_56 (m : ℕ) [NeZero m] (matrix_linear_iff_lem_194 : ∀ α, m ≤ q α) (h_step_hyp_4534 : ∀ α, q α ≤ Q α) :
    ∃ (A : towerBound → ∀ α, ZMod (Q α)) (X : towerBound → ∀ α, ZMod (q α)) (IsPolynomialRingsLePred180 IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m)
      (T : towerBound → ∀ α, Fin (q α / m)),
      MatrixLinearNs1134 (fun o => (A o, X o)) ∧ MatrixLinearNs1134 (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o)) ∧
      (∀ α, card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, card_abs_prod_le_lem (fun o => IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α + IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((IsZmodZmodEqPred20 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (IsPolynomialRingsLePred180 o, IsArtinGaloisExistsPred496 o)) T ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisExistsPred496 T) ∧
      CombinatoricsGraphNs454 (fun α => mvpoly_poly_eq_lem_28 (fun o => X o α) (mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α))) ∧
      ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X o α) o ≠ core_arithmetic_iff_lem_206 (fun o => IsArtinGaloisExistsPred496 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((matrix_linear_iff_lem_194 α).trans (h_step_hyp_4534 α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (matrix_linear_iff_lem_194 α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := sum_eq_zero_of_submodule_card_lem
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨h_step_hyp_53648, h_le_hyp_2188⟩ := (convex_measure_iff_lem_316 (E := fun α o => W o α)).1 hW
  have h_log_hyp_334 : MatrixLinearNs1134 (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (convex_measure_eq_lem_4684 (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => convex_measure_prop_lem_1580 (card_zmod_le_lem_52 _ _) (card_zmod_le_lem_52 _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact convex_measure_eq_lem_4042 h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    convex_measure_eq_lem_6298 (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (convex_measure_eq_lem_4042 hW e2)
  obtain ⟨h_step_hyp_336, -, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 h2
  have h_step_hyp_25448 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let matrix_linear_eq_lem_9940 : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact convex_measure_eq_lem_6298 (E' := fun o α => (W o α).1.1) (convex_measure_eq_lem_4042 h2 matrix_linear_eq_lem_9940)
  have h_le_hyp_4984 : ∀ α, MatrixLinearNs1134 fun o => (W o α).1.2.2 := fun α => by
    let matrix_linear_eq_lem_662 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact convex_measure_eq_lem_6298 (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (convex_measure_eq_lem_4042 (h_step_hyp_53648 α) matrix_linear_eq_lem_662)
  have h_le_hyp_10942 : ∀ α, MatrixLinearNs1134 fun o => (W o α).2.2.2 := fun α => by
    let matrix_linear_eq_lem_662 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact convex_measure_eq_lem_6298 (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (convex_measure_eq_lem_4042 (h_step_hyp_53648 α) matrix_linear_eq_lem_662)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, h_log_hyp_334, h_step_hyp_336, ?_, ?_, ?_, h_step_hyp_26658, h_step_hyp_25448,
    core_arithmetic_eq_lem_23552 h_le_hyp_2188 (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (convex_measure_le_lem_3416 fun o ho => ?_).trans (convex_measure_le_of_zmod_lem_154 (h_le_hyp_4984 α))
    by_contra hb
    exact ho (zmod_eq_lem_970 hb).symm
  · intro α
    refine (convex_measure_le_lem_3416 fun o ho => ?_).trans (convex_measure_le_of_zmod_lem_154 (h_le_hyp_10942 α))
    by_contra hb
    exact ho (zmod_eq_lem_970 hb).symm
  · intro α
    set A : towerBound → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with combinatoricsGraphDef_90
    set X : towerBound → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with h_mem_hyp_2866
    set IsPolynomialRingsLePred180 : towerBound → σ → ZMod m := fun o α => (W o α).1.1 with h_step_hyp_39926
    set IsArtinGaloisExistsPred496 : towerBound → σ → ZMod m := fun o α => (W o α).2.1 with h_step_hyp_19338
    obtain ⟨hA, hX, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.1 h_log_hyp_334
    have h_step_hyp_15150 : ∀ α, MatrixLinearNs1134 fun o => A o α := ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).1
    have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := ((convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      h_step_hyp_21134.mono (CombinatoricsGraphNs104.convex_measure_exists_lem_434 A fun a => a α) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 X fun x => x α)
    have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => A o α) (fun o => X o α)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_15150 α, h_step_hyp_7040 α, hI⟩
    have h_step_hyp_8266 : card_abs_prod_le_lem (fun o => IsPolynomialRingsLePred180 o α ≠ matrixLinearDef_666 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (convex_measure_le_lem_3416 fun o ho => ?_).trans (convex_measure_le_of_zmod_lem_154 (h_le_hyp_4984 α))
      by_contra hb
      exact ho (zmod_eq_lem_970 hb).symm
    have h_step_hyp_42726 : card_abs_prod_le_lem (fun o => IsArtinGaloisExistsPred496 o α ≠ matrixLinearDef_666 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (convex_measure_le_lem_3416 fun o ho => ?_).trans (convex_measure_le_of_zmod_lem_154 (h_le_hyp_10942 α))
      by_contra hb
      exact ho (zmod_eq_lem_970 hb).symm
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
      rw [zmod_eq_lem_814 _ _ h3]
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
        add_le_add (add_le_add h_step_hyp_8266 h_step_hyp_42726) (convex_measure_le_of_zmod_lem_32 hP)
  · intro α
    refine (convex_measure_le_lem_3416 fun o ho => ?_).trans (convex_measure_le_of_zmod_lem_154 (h_le_hyp_10942 α))
    by_contra hb
    apply ho
    simp only [core_arithmetic_iff_lem_206]
    rw [convex_measure_eq_of_zmod_lem_506 hb]
    push_cast
    ring

end ArtinDedekindLSeries.ConvexMeasureNs406
