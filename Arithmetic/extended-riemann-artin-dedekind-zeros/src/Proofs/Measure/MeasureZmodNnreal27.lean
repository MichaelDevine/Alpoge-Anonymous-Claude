module
public import Proofs.Measure.MeasureZmodFilter25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs26
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private def zmodDef_195 (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem zmod_eq_lem_109 {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    zmodDef_195 Q m (a, z) = (a.val : ZMod m) := by
  simp [zmodDef_195, h]

private theorem zmod_finset_le_lem (Q m : ℕ) [NeZero Q] :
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

private theorem card_lem_46 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have aux_sym_9143 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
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
    have hnq : n < Q := lt_of_lt_of_le hn.1 aux_sym_9143
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem zmod_finset_eq_lem (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => zmodDef_195 Q m p = c).card = Q := by
  classical
  have aux_sym_9143 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have aux_sym_7472 : ∀ a : ZMod Q, (∑ z : ZMod m, if zmodDef_195 Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [zmodDef_195, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [zmodDef_195, hb, hc, ZMod.card]
      · simp [zmodDef_195, hb]
  simp_rw [aux_sym_7472]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, zmod_finset_le_lem,
    card_lem_46 Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem aux_lem_31083 (Q m : ℕ) [NeZero Q] [NeZero m] : AuxNs234 (zmodDef_195 Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, zmod_finset_eq_lem, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem aux_lem_14049 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : AuxNs234 f) (hg : AuxNs234 g) : AuxNs234 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem aux_lem_5835 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, AuxNs234 (f α)) :
    AuxNs234 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
private theorem le_of_zmod_lem_19 {Q m : ℕ} [NeZero Q] [NeZero m] {V : aux_sym_1797 → ZMod Q} (hV : AuxNs2909 V) :
    aux_sym_297 (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have aux_sym_9143 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [aux_eq_lem_2616 hV (fun x : ZMod Q => Q / m * m ≤ x.val), aux_sym_10343.aux_sym_297, ZMod.card]
  have hc := zmod_finset_le_lem Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
private theorem le_of_zmod_lem_28 {Q m : ℕ} [NeZero Q] [NeZero m] {V : aux_sym_1797 → ZMod Q} (hV : AuxNs2909 V) (Z : aux_sym_1797 → ZMod m) :
    aux_sym_297 (fun o => zmodDef_195 Q m (V o, Z o) ≠ aux_sym_4713 m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | zmodDef_195 Q m (V o, Z o) ≠ aux_sym_4713 m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [zmod_eq_lem_109 _ hb]
    simp [aux_sym_4713]
  calc aux_sym_297 (fun o => zmodDef_195 Q m (V o, Z o) ≠ aux_sym_4713 m (fun o' => ((V o').val : ℤ)) o)
      = aux_sym_7730.real {o | zmodDef_195 Q m (V o, Z o) ≠ aux_sym_4713 m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ aux_sym_7730.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := le_of_zmod_lem_19 hV

private theorem card_lem_12 (Q : ℕ) [NeZero Q] (x : ℕ) :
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

private theorem zmod_sum_le_lem_3 (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have h_step_5657 : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← h_step_5657, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
private theorem le_of_zmod_lem_51 {Q q : ℕ} [NeZero Q] [NeZero q] {V : aux_sym_1797 → ZMod Q × ZMod q} (hV : AuxNs2909 V) :
    aux_sym_297 (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_lem_12 Q x.val)
      _ ≤ q * q := zmod_sum_le_lem_3 q
  rw [aux_eq_lem_2616 hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), aux_sym_10343.aux_sym_297, Fintype.card_prod,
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

private theorem zmod_eq_lem_3 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zmod_le_lem_26 (m : ℕ) [NeZero m] {A : aux_sym_1797 → ∀ α, ZMod (Q α)} {X : aux_sym_1797 → ∀ α, ZMod (q α)}
    (h : AuxNs2909 fun o => (A o, X o)) :
    AuxNs2909 (fun o => zmodDef_292 (A o) (X o)) ∧ ∃ aux_sym_9478 aux_sym_9697 : aux_sym_1797 → σ → ZMod m, AuxNs2909 (fun o => (aux_sym_9478 o, aux_sym_9697 o)) ∧
      (∀ α, aux_sym_297 (fun o => aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, aux_sym_297 (fun o => aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, aux_sym_297 (fun o => aux_sym_9478 o α + aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, h_step_34477⟩ := aux_sym_3104.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmodDef_292 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zmodDef_292]) rfl }
    have h2 : AuxNs2909 (aux_sym_352 (fun o => zmodDef_292 (A o) (X o)) X) := aux_sym_1069.aux_lem_17925 h e
    exact aux_sym_1069.aux_sym_9113 h2
  · obtain ⟨Z, aux_sym_5944, h_step_26341⟩ := aux_lem_9289 ((σ → ZMod m) × (σ → ZMod m)) h.1
    let aux_sym_9478 : aux_sym_1797 → σ → ZMod m := fun o α => zmodDef_195 (Q α) m (A o α, (Z o).1 α)
    let aux_sym_9697 : aux_sym_1797 → σ → ZMod m := fun o α => zmodDef_195 (q α) m (X o α, (Z o).2 α)
    have hW : AuxNs2909 (aux_sym_352 (fun o => (A o, X o)) Z) := aux_sym_3104.2 ⟨h, aux_sym_5944, h_step_26341.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := aux_sym_1069.aux_lem_17925 hW e
    have hB : AuxNs234 (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => zmodDef_195 (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => zmodDef_195 (q α) m (x α))) :=
      aux_lem_14049 (aux_lem_5835 fun α => aux_lem_31083 (Q α) m)
        (aux_lem_5835 fun α => aux_lem_31083 (q α) m)
    have hE : AuxNs2909 (fun o => (aux_sym_9478 o, aux_sym_9697 o)) := hV.comp hB
    have h_step_13381 : ∀ α, AuxNs2909 fun o => A o α := ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).1
    have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1
    have h_step_7257 : ∀ α, aux_sym_297 (fun o => aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => le_of_zmod_lem_28 (V := fun o => A o α) (h_step_13381 α) (fun o => (Z o).1 α)
    have h_step_37732 : ∀ α, aux_sym_297 (fun o => aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => le_of_zmod_lem_28 (V := fun o => X o α) (h_step_6166 α) (fun o => (Z o).2 α)
    refine ⟨aux_sym_9478, aux_sym_9697, hE, h_step_7257, h_step_37732, fun α => ?_⟩
    have h_step_23585 : Indep (fun o => A o α) (fun o => X o α) :=
      h_step_34477.mono (aux_sym_1069.aux_lem_24822 A fun a => a α) (aux_sym_1069.aux_lem_24822 X fun x => x α)
    have hP : AuxNs2909 (aux_sym_352 (fun o => A o α) (fun o => X o α)) := aux_sym_3104.2 ⟨h_step_13381 α, h_step_6166 α, h_step_23585⟩
    have hsub : {o | aux_sym_9478 o α + aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [aux_sym_4713, zmodDef_292]
      rw [zmod_eq_lem_3 _ _ h3]
      push_cast
      rfl
    calc aux_sym_297 (fun o => aux_sym_9478 o α + aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o)
        = aux_sym_7730.real {o | aux_sym_9478 o α + aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ aux_sym_7730.real (({o | aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ aux_sym_7730.real ({o | aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o}) +
          aux_sym_7730.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ aux_sym_7730.real {o | aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o} +
          aux_sym_7730.real {o | aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o} +
          aux_sym_7730.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (h_step_7257 α) (h_step_37732 α)) (le_of_zmod_lem_51 hP)

end aux_sym_10207.aux_sym_142.MeasureZmodNs26
