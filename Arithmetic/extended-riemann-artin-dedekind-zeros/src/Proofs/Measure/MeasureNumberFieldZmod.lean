module
public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasureGaloisNumberField107
public import Proofs.ZMod.ZmodFinsetCardLe6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureNumberFieldNs6
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.MeasureGaloisNs134

section aux_sym_10408
variable {q m : ℕ} [NeZero q] [NeZero m]

def zmodDef_4 (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then zmodDef_58 p.1 else p.2

theorem card_eq_of_zmod_lem (c : ZMod q) :
    Fintype.card {p // zmodDef_4 (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if zmodDef_4 (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [zmodDef_4, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (zmodDef_58 s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (zmod_iff_lem_26 hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), zmodDef_58 s ≠ c := by
          rintro s rfl; exact hc (by rw [aux_sym_2104]; exact aux_sym_7080 s)
        have aux_sym_8036 : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, aux_sym_8036]
    · simp only [zmodDef_4, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact card_lem_46
    simpa using hl
  · simp [hc]

def zmodDef_270 {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => zmodDef_4 (p.1 j, p.2 j)

theorem aux_lem_32043 {D : Type} [Fintype D] [DecidableEq D] : AuxNs234 (zmodDef_270 (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // zmodDef_270 (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // zmodDef_4 r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_eq_of_zmod_lem, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end aux_sym_10408

theorem zmod_eq_lem_206 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : aux_sym_8728 D q) : zmodDef_268 b a (aux_sym_1850 b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [zmodDef_268, aux_sym_9833.Field.aux_sym_1850, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end aux_sym_10207.AuxNs3964.MeasureNumberFieldNs6

end
