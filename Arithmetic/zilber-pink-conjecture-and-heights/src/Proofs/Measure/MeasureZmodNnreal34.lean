module
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def zmodDef_195 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def zmodDef_58 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem aux_sym_7080 (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem aux_sym_2104 (c : ZMod m × Fin (q / m)) : (zmodDef_58 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold zmodDef_58
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((aux_sym_7080 c).trans_le (Nat.div_mul_le_self q m))]

private theorem zmod_iff_lem_26 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = zmodDef_58 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [aux_sym_2104, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have aux_sym_6589 := aux_sym_2104 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [aux_sym_6589, ZMod.val_natCast, e1]
    · simp only [aux_sym_6589, e2]

omit [NeZero m] in
private theorem card_lem_46 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem zmod_finset_lt_lem : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_lem_46, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_lem_101 (c : ZMod m × Fin (q / m)) : Fintype.card {p // zmodDef_195 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if zmodDef_195 (x, u) = c then 1 else 0) =
      (if x = zmodDef_58 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), zmodDef_195 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [zmodDef_195, h]
      simp only [hx, zmod_iff_lem_26 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have aux_sym_8036 : x ≠ zmodDef_58 c := by
        rintro rfl; exact h (by rw [aux_sym_2104]; exact aux_sym_7080 c)
      have hx : ∀ u : ZMod m × Fin (q / m), zmodDef_195 (x, u) = u := fun u => by simp [zmodDef_195, h]
      simp [hx, aux_sym_8036, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, zmod_finset_lt_lem, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def zmodDef_154 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => zmodDef_195 (p.1 α, p.2 α)

private theorem aux_lem_16833 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    AuxNs234 (zmodDef_154 (q := q) (m := m)) := by
  intro c
  let e : {p // zmodDef_154 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // zmodDef_195 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_lem_101, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem zmod_le_lem_13 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun o α => X α o) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → aux_sym_1797 → ZMod m) (Q : (α : σ) → aux_sym_1797 → Fin (q α / m)),
      AuxNs2909 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, aux_sym_297 (fun o => aux_sym_1850 (X α) o ≠ aux_sym_1850 (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨aux_sym_7621, hIX⟩ := hX.1
  obtain ⟨h_step_45662, h_step_5212⟩ := aux_sym_5944
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, aux_sym_5952, hU, h_step_9611⟩ := aux_lem_31689 ((α : σ) → ZMod m × Fin (q α / m)) (aux_sym_7621 ∪ h_step_45662)
  have aux_sym_6465 := aux_sym_1069.aux_sym_10659 h_step_9611
  have h_step_36681 : Indep (fun o α => X α o) U :=
    of_finset_lem_76 hIX aux_sym_6465 (Finset.disjoint_of_subset_left Finset.subset_union_left aux_sym_5952)
  have h_step_49227 : Indep U (aux_sym_352 (fun o α => X α o) Z) :=
    of_finset_lem_76 aux_sym_6465 (aux_sym_1069.aux_lem_1273 hIX h_step_5212) aux_sym_5952.symm
  have h_step_36612 : Indep (aux_sym_352 U (fun o α => X α o)) Z := (Indep.aux_lem_58 h_step_49227 hXZ).1
  have hF : AuxNs2909 (zmodDef_154 ∘ aux_sym_352 (fun o α => X α o) U) := (aux_sym_3104.2 ⟨hX, hU, h_step_36681⟩).comp aux_lem_16833
  refine ⟨fun α o => (zmodDef_154 ((fun α => X α o), U o) α).1, fun α o => (zmodDef_154 ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine h_step_36612.mono ?_ (aux_sym_1069.aux_lem_22342 Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | aux_sym_1850 (X α) o ≠ aux_sym_1850 (fun o => (zmodDef_154 ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((zmodDef_154 ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : zmodDef_154 ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [zmodDef_154, zmodDef_195, hlt]
      simp only [aux_sym_1850, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have h_step_5195 : AuxNs2909 (X α) := ((aux_iff_lem_1763.1 hX).1 α)
    calc aux_sym_297 (fun o => aux_sym_1850 (X α) o ≠ aux_sym_1850 (fun o => (zmodDef_154 ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((zmodDef_154 ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ aux_sym_297 (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [aux_sym_1069.aux_eq_lem_2616 h_step_5195 (fun x => ¬ x.val < q α / m * m)]
        unfold aux_sym_10343.aux_sym_297
        rw [ZMod.card]
        congr 2
        convert zmod_finset_lt_lem (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem aux_lem_33213 {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 ω S n q) {X : (α : σ) → aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun o α => X α o) : AuxNs5212 ω S n a fun α => aux_sym_1850 (X α) := by
  obtain ⟨hA, hcard, aux_sym_5417⟩ := hst
  obtain ⟨aux_sym_7621, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.aux_decl_1006 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [aux_sym_1850, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, aux_sym_5417 P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have aux_sym_1714 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_step_43576 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, h_step_4984, -, hpr⟩ := zmod_le_lem_13 hX (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (of_finset_lem_76 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) aux_sym_1714
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : AuxNs2909 (aux_sym_352 (fun o α => E α o) (fun o α => Q α o)) := aux_sym_1069.aux_lem_17925 h_step_4984 e
  refine ⟨E, aux_sym_1069.aux_sym_9113 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 (X α)) o} ⊆
      {o | aux_sym_1850 (X α) o ≠ aux_sym_1850 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [aux_sym_4713]
    rw [heq]
    simp only [aux_sym_1850, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have aux_sym_2439 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_step_34073 := (hq α).2 P hP
  calc aux_sym_297 (fun o => E α o ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 (X α)) o)
      ≤ aux_sym_297 (fun o => aux_sym_1850 (X α) o ≠ aux_sym_1850 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ aux_sym_358 S := by
      rw [div_le_iff₀ aux_sym_2439, aux_sym_358, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_step_43576 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end aux_sym_9833
