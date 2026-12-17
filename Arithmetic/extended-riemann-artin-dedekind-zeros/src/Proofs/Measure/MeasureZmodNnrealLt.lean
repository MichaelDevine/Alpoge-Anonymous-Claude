module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodNnreal27

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_1917
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.aux_sym_142
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem lt_of_zmod_lem_5 {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem eq_of_zmod_lem_289 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((lt_of_zmod_lem_5 _ _).trans_le (Nat.div_mul_le_self N m))
private theorem zmod_card_le_lem_14 (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem aux_lem_28055 (N m : ℕ) [NeZero N] [NeZero m] : AuxNs234 (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have aux_sym_6589 : v = c := by
            by_cases aux_sym_6589 : N / m * m ≤ v.val
            · simpa [mk, aux_sym_6589] using hp
            · exfalso
              have h1 := eq_of_zmod_lem_289 (p := (e, t, v)) aux_sym_6589
              rw [hp] at h1
              have := lt_of_zmod_lem_5 (N := N) e t
              simp only at h1
              omega
          subst aux_sym_6589
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have aux_sym_446 : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have aux_sym_2075 : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  aux_sym_446
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro aux_sym_6589
          have := p.2
          simp only [mk, aux_sym_6589, ite_true] at this
          exact hc (this ▸ aux_sym_6589)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, aux_sym_2075⟩, v.1), by
          have h1 := eq_of_zmod_lem_289 (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, aux_sym_2075⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have aux_sym_6589 : ¬ N / m * m ≤ v.val := by
            intro aux_sym_6589
            simp only [mk, aux_sym_6589, ite_true] at hp
            exact hc (hp ▸ aux_sym_6589)
          have h1 := eq_of_zmod_lem_289 (p := (e,      t, v)) aux_sym_6589
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have aux_sym_3024 : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have h_step_37899 : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext h_step_37899) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [aux_sym_3024, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, zmod_card_le_lem_14]
    ring
private theorem le_of_zmod_lem_67 {N m : ℕ} [NeZero N] [NeZero m] {V : aux_sym_1797 → ZMod N} (hV : AuxNs2909 V) :
    aux_sym_297 (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [aux_eq_lem_2616 hV (fun x : ZMod N => N / m * m ≤ x.val), aux_sym_10343.aux_sym_297, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := zmod_card_le_lem_14 N m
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
private theorem zmod_finset_le_lem_6 (N : ℕ) [NeZero N] (x : ℕ) :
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
private theorem zmod_sum_le_lem (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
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
private theorem le_of_zmod_lem_15 {Q q : ℕ} [NeZero Q] [NeZero q] {V : aux_sym_1797 → ZMod Q × ZMod q} (hV : AuxNs2909 V) :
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => zmod_finset_le_lem_6 Q x.val)
      _ ≤ q * q := zmod_sum_le_lem q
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
private theorem zmod_eq_lem_184 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem aux_lem_28882 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : AuxNs234 f) (hg : AuxNs234 g) : AuxNs234 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem aux_lem_20905 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, AuxNs234 (f α)) :
    AuxNs234 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem aux_lem_30452 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    (f : ∀ α, Γ α → Δ α) : AuxNs2970 fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, h_step_32633⟩ := h.aux_lem_24768
  have h1 : AuxNs2970 fun α => aux_decl_574 g (fun o => f α (Z α o)) :=
    of_finset_lem_367 (fun α => aux_lem_12682 (h_step_32633 α) (aux_lem_24822 _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.aux_decl_1006 (h.1 α) (aux_lem_24822 _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.aux_decl_1006 (Loc.aux_decl_151 h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, aux_decl_574 g (fun o => f α (Z α o)) ω = c α) =
      aux_decl_574 g (fun o => ∀ α, f α (Z α o) = c α) from rfl, aux_eq_lem_7317 g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.aux_decl_1006 (hL α) fun o o' ho => by rw [ho]
  exact aux_eq_lem_7317 g hA'
private theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho
private theorem zmod_eq_lem_215 {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [eq_of_zmod_lem_289 h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem zmod_le_lem_29 (m : ℕ) [NeZero m] (aux_sym_1714 : ∀ α, m ≤ q α) (h_step_3981 : ∀ α, q α ≤ Q α) :
    ∃ (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (X : aux_sym_1797 → ∀ α, ZMod (q α)) (aux_sym_9478 aux_sym_9697 : aux_sym_1797 → σ → ZMod m)
      (T : aux_sym_1797 → ∀ α, Fin (q α / m)),
      AuxNs2909 (fun o => (A o, X o)) ∧ AuxNs2909 (fun o => (aux_sym_9478 o, aux_sym_9697 o)) ∧
      (∀ α, aux_sym_297 (fun o => aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, aux_sym_297 (fun o => aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, aux_sym_297 (fun o => aux_sym_9478 o α + aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((zmodDef_292 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (aux_sym_9478 o, aux_sym_9697 o)) T ∧ AuxNs2909 (aux_sym_352 aux_sym_9697 T) ∧
      AuxNs2970 (fun α => aux_sym_352 (fun o => X o α) (aux_sym_352 (fun o => aux_sym_9697 o α) (fun o => T o α))) ∧
      ∀ α, aux_sym_297 (fun o => aux_sym_1850 (fun o => X o α) o ≠ aux_sym_1850 (fun o => aux_sym_9697 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((aux_sym_1714 α).trans (h_step_3981 α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (aux_sym_1714 α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := aux_lem_9289
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨h_step_47483, h_step_8023⟩ := (aux_iff_lem_1763 (E := fun α o => W o α)).1 hW
  have h_step_34477 : AuxNs2909 (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (aux_lem_20905 (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => aux_lem_28882 (aux_lem_28055 _ _) (aux_lem_28055 _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_lem_17925 h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : AuxNs2909 (aux_sym_352 (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    aux_sym_9113 (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (aux_lem_17925 hW e2)
  obtain ⟨h_step_266, -, h_step_23585⟩ := aux_sym_3104.1 h2
  have h_step_22511 : AuxNs2909 (aux_sym_352 (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let aux_sym_7858 : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_9113 (E' := fun o α => (W o α).1.1) (aux_lem_17925 h2 aux_sym_7858)
  have h_step_17920 : ∀ α, AuxNs2909 fun o => (W o α).1.2.2 := fun α => by
    let aux_sym_755 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_9113 (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (aux_lem_17925 (h_step_47483 α) aux_sym_755)
  have h_step_39105 : ∀ α, AuxNs2909 fun o => (W o α).2.2.2 := fun α => by
    let aux_sym_755 : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact aux_sym_9113 (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (aux_lem_17925 (h_step_47483 α) aux_sym_755)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, h_step_34477, h_step_266, ?_, ?_, ?_, h_step_23585, h_step_22511,
    aux_lem_30452 h_step_8023 (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (aux_le_lem_8408 fun o ho => ?_).trans (le_of_zmod_lem_67 (h_step_17920 α))
    by_contra hb
    exact ho (zmod_eq_lem_215 hb).symm
  · intro α
    refine (aux_le_lem_8408 fun o ho => ?_).trans (le_of_zmod_lem_67 (h_step_39105 α))
    by_contra hb
    exact ho (zmod_eq_lem_215 hb).symm
  · intro α
    set A : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with aux_sym_1012
    set X : aux_sym_1797 → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with h_step_37235
    set aux_sym_9478 : aux_sym_1797 → σ → ZMod m := fun o α => (W o α).1.1 with h_step_35242
    set aux_sym_9697 : aux_sym_1797 → σ → ZMod m := fun o α => (W o α).2.1 with h_step_17103
    obtain ⟨hA, hX, h_step_18699⟩ := aux_sym_3104.1 h_step_34477
    have h_step_13381 : ∀ α, AuxNs2909 fun o => A o α := ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).1
    have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      h_step_18699.mono (aux_sym_1069.aux_lem_24822 A fun a => a α) (aux_sym_1069.aux_lem_24822 X fun x => x α)
    have hP : AuxNs2909 (aux_sym_352 (fun o => A o α) (fun o => X o α)) := aux_sym_3104.2 ⟨h_step_13381 α, h_step_6166 α, hI⟩
    have h_step_7257 : aux_sym_297 (fun o => aux_sym_9478 o α ≠ aux_sym_4713 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (aux_le_lem_8408 fun o ho => ?_).trans (le_of_zmod_lem_67 (h_step_17920 α))
      by_contra hb
      exact ho (zmod_eq_lem_215 hb).symm
    have h_step_37732 : aux_sym_297 (fun o => aux_sym_9697 o α ≠ aux_sym_4713 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (aux_le_lem_8408 fun o ho => ?_).trans (le_of_zmod_lem_67 (h_step_39105 α))
      by_contra hb
      exact ho (zmod_eq_lem_215 hb).symm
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
      rw [zmod_eq_lem_184 _ _ h3]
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
        add_le_add (add_le_add h_step_7257 h_step_37732) (le_of_zmod_lem_15 hP)
  · intro α
    refine (aux_le_lem_8408 fun o ho => ?_).trans (le_of_zmod_lem_67 (h_step_39105 α))
    by_contra hb
    apply ho
    simp only [aux_sym_1850]
    rw [eq_of_zmod_lem_289 hb]
    push_cast
    ring

end aux_sym_10207.aux_sym_1917
