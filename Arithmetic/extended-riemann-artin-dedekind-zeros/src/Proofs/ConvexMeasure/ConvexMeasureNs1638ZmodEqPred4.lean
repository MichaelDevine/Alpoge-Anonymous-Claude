module
public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.QuantitativeSplitZmodZmodLt
public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs1638
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.ArtinGaloisSplitNs

section CoreArithmeticNs3786
variable {q m : ℕ} [NeZero q] [NeZero m]

def IsZmodEqPred4 (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then IsZmodZmodLtPred4 p.1 else p.2

theorem card_prop_of_zmod_lem (c : ZMod q) :
    Fintype.card {p // IsZmodEqPred4 (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if IsZmodEqPred4 (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [IsZmodEqPred4, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (IsZmodZmodLtPred4 s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (zmod_iff_lem_98 hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), IsZmodZmodLtPred4 s ≠ c := by
          rintro s rfl; exact hc (by rw [zmod_iff_lem_22]; exact artin_galois_lt_of_zmod_lem_2 s)
        have coeff_ne_zero_of_val_lem : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, coeff_ne_zero_of_val_lem]
    · simp only [IsZmodEqPred4, h, ite_false]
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
      rw [← Fintype.card_subtype]; exact card_mem_lem_20
    simpa using hl
  · simp [hc]

def zmodZmodDef_254 {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => IsZmodEqPred4 (p.1 j, p.2 j)

theorem convex_measure_eq_lem_7408 {D : Type} [Fintype D] [DecidableEq D] : CoreArithmeticNs118 (zmodZmodDef_254 (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // zmodZmodDef_254 (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // IsZmodEqPred4 r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_prop_of_zmod_lem, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end CoreArithmeticNs3786

theorem zmod_eq_lem_922 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : convexMeasureDef_696 D q) : zmodDef_370 b a (core_arithmetic_iff_lem_206 b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [zmodDef_370, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs1638

end
