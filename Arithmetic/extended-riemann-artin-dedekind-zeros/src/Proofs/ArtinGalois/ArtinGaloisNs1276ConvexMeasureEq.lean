module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart10
public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1276
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_of_abs_lem_6 (w : CombinatoricsGraphNs232 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : towerBound → convexMeasureDef_696 w.D q') (h_eq_hyp_9606 : κ → towerBound → convexMeasureDef_696 w.D q)
    (h_step_hyp_56156 : κ → towerBound → convexMeasureDef_696 w.D q₂) (hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X fun o k => h_step_hyp_56156 k o)) :
    card_abs_prod_le_lem (fun o => (fun k => w.zmodDef_188 1 (h_eq_hyp_9606 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o) ≠
             fun k j => (((w.zmodDef_188 1 (h_step_hyp_56156 k) (fun o' => -w.artinGaloisDef_1058 1 X o') o j).val : ℕ) : ZMod q)) ≤
      card_abs_prod_le_lem (fun o => ∃ k j, ((h_step_hyp_56156 k o j).val : ℕ) ≠ (h_eq_hyp_9606 k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : convexMeasureDef_696 w.D q') (j : w.D), (w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (-core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.artin_galois_eq_lem_4590]
  refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (B := fun o => ∃ k j, ((h_step_hyp_56156 k o j).val : ℕ) ≠ (h_eq_hyp_9606 k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (h_step_hyp_56156 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (h_step_hyp_56156 k o j).val = (h_eq_hyp_9606 k o j).val := by
      by_contra coeff_ne_zero_of_val_lem
      exact h1 ⟨k, j, coeff_ne_zero_of_val_lem⟩
    have e2 : (X o j).val ≤ (h_step_hyp_56156 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, coreArithmeticDef_818, zmodDef_370, Pi.add_apply, hrep]
    have hy : h_step_hyp_56156 k o j = (((h_step_hyp_56156 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : h_eq_hyp_9606 k o j = (((h_step_hyp_56156 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : h_step_hyp_56156 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((h_step_hyp_56156 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (CombinatoricsGraphNs674.sum_exists_lem_184 _ _).trans ?_
    have hp := convex_measure_iff_lem_102.1 hU'
    have h_step_hyp_46074 : ∀ x : κ × w.D, card_abs_prod_le_lem (fun o => (h_step_hyp_56156 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : MatrixLinearNs1134 fun o => h_step_hyp_56156 x.1 o x.2 :=
        CombinatoricsGraphNs674.convex_measure_eq_lem_5760 (((convex_measure_iff_lem_316 (E := fun k o => h_step_hyp_56156 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => h_step_hyp_56156 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show h_step_hyp_56156 x.1 o = h_step_hyp_56156 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := ConvexMeasureNs72.card_le_lem_1186 (E := fun o => h_step_hyp_56156 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v core_arithmetic_eq_lem_15176 => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at core_arithmetic_eq_lem_15176
            simpa using core_arithmetic_eq_lem_15176
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), card_abs_prod_le_lem (fun o => (h_step_hyp_56156 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => h_step_hyp_46074 x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1276
