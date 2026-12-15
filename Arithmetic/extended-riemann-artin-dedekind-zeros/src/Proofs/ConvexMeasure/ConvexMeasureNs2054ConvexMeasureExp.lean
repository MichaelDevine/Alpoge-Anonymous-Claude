module
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs2054

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_of_exp_zmod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {S : CoreArithmeticNs3364} {Q Q₂ q : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 S Q a) (J₂ : w.ConvexMeasureNs1206 S Q₂ a) {B : towerBound → ZMod Q} {X : towerBound → ZMod q}
    {D : towerBound → ZMod Q₂} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) (hD : MatrixLinearNs1134 D) (h_le_hyp_12454 : Indep D (mvpoly_poly_eq_lem_28 B X))
    (hQ₂ : 4 * (Q : ℝ) ≤ S.τ * Q₂) (hcard : (Q₂ : ℝ) ≤ Real.exp S.T) (h_step_hyp_4534 : 4 * (q : ℝ) ≤ Q) {o : ℝ}
    (hip : tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ o) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) X) ∧
      dist (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B))
        (absDef_484 X (J₂.Y (mvpolyPolyDef_12 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)) (core_arithmetic_iff_lem_206 X)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂)))) ≤
        (70 * S.e + 20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) +
          Real.sqrt (2 * o + 2 * (70 * S.e + 20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T) *
            Real.sqrt (Real.log Q)) := by
  classical
  set V : towerBound → ZMod Q := mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) with h_step_hyp_56340
  set B₂ : towerBound → ZMod Q₂ := fun ω => D ω + (((B ω).val : ℕ) : ZMod Q₂) with h_step_hyp_45902
  set W : towerBound → ZMod Q₂ := mvpolyPolyDef_12 D (core_arithmetic_iff_lem_206 V) with h_eq_hyp_5796
  set W' : towerBound → ZMod Q₂ := mvpolyPolyDef_12 B₂ (core_arithmetic_iff_lem_206 X) with h_step_hyp_50552
  have hB : MatrixLinearNs1134 B := ((convex_measure_iff_lem_102).1 hBX).1
  have hX : MatrixLinearNs1134 X := ((convex_measure_iff_lem_102).1 hBX).2.1
  have h_step_hyp_35438 : Indep B X := ((convex_measure_iff_lem_102).1 hBX).2.2
  have hV : MatrixLinearNs1134 V := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 hBX (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q)))
  have h_step_hyp_47076 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 B X) := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    simp only [h_step_hyp_56340, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h.1, h.2]
  have h_step_hyp_9514 : Indep D V := h_le_hyp_12454.mono (fun _ _ h => h) h_step_hyp_47076
  have h_step_hyp_6612 : Indep D (core_arithmetic_iff_lem_206 V) := h_le_hyp_12454.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [core_arithmetic_iff_lem_206, h_step_hyp_47076 ω ω' h])
  have hW : MatrixLinearNs1134 W := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 ((convex_measure_iff_lem_102).2 ⟨hD, hV, h_step_hyp_9514⟩)
    (fun v : ZMod Q => (((v.val : ℤ)) : ZMod Q₂)))
  have h_step_hyp_32504 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B X)) := (convex_measure_iff_lem_102).2 ⟨hD, hBX, h_le_hyp_12454⟩
  have h_step_hyp_17084 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₂ (mvpoly_poly_eq_lem_28 B X)) :=
    MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_32504 (fun artin_galois_eq_lem_2998 : ZMod Q × ZMod q => (((artin_galois_eq_lem_2998.1.val : ℕ)) : ZMod Q₂))
  have hB₂ : MatrixLinearNs1134 B₂ := ((convex_measure_iff_lem_102).1 h_step_hyp_17084).1
  have h_step_hyp_43188 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₂ X) := (convex_measure_iff_lem_102).2 ⟨hB₂, hX,
    ((convex_measure_iff_lem_102).1 h_step_hyp_17084).2.2.mono (fun _ _ h => h) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; exact h.2)⟩
  have hW' : MatrixLinearNs1134 W' := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_43188 (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₂)))
  have hτ := S.core_arithmetic_lt_lem_244
  have he := S.polynomial_rings_lt_lem_40
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_hyp_11076 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hunit : dist (J₂.Y W ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤ 50 * S.e := by
    refine ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w J₂ J (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      hD.1 (by simpa [ZMod.card] using hcard) hV h_step_hyp_9514.symm (fun d : ZMod Q₂ => ((d.val : ℕ) : ℤ)) hW ?_
    have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := D) (V := core_arithmetic_iff_lem_206 V) hD h_step_hyp_6612 (m := Q) (fun ω => by
      have h1 : ((V ω).val : ℝ) < Q := by exact_mod_cast ZMod.val_lt (V ω)
      simp only [core_arithmetic_iff_lem_206]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q : ℝ) / Q₂ ≤ S.τ / 4 := by
      rw [div_le_div_iff₀ h_step_hyp_11076 (by norm_num)]
      linarith
    refine le_trans (le_of_eq ?_) (h_eq_hyp_636.trans hle)
    simp [core_arithmetic_iff_lem_206, W]
  have h_step_hyp_30140 : dist (J₂.Y W) (J₂.Y W') ≤ 20 * S.e + 20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    refine CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w J₂ J₂ hW hW' ?_ ?_
    · rw [div_le_iff₀ h_lt_hyp_742]; linarith
    · have h_step_hyp_11452 : Indep B (core_arithmetic_iff_lem_206 X) := h_step_hyp_35438.mono (fun _ _ h => h) (fun ω ω' h => by simp only [core_arithmetic_iff_lem_206, h])
      have h_eq_hyp_636 := convex_measure_ne_lem_50 (X := B) (V := core_arithmetic_iff_lem_206 X) hB h_step_hyp_11452 (m := q) (fun ω => by
        have h1 : ((X ω).val : ℝ) < q := by exact_mod_cast ZMod.val_lt (X ω)
        simp only [core_arithmetic_iff_lem_206]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
      refine le_trans ?_ h_eq_hyp_636
      unfold card_abs_prod_le_lem
      refine measureReal_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro coeff_ne_zero_of_val_lem
      apply hω
      have hne' : (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) ω).val : ℤ)) = ((B ω).val : ℤ) + ((X ω).val : ℤ) := coeff_ne_zero_of_val_lem
      have h_step_hyp_848 : W ω = W' ω := by
        show D ω + ((((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ω).val : ℤ) : ZMod Q₂) =
          (D ω + (((B ω).val : ℕ) : ZMod Q₂)) + (((X ω).val : ℤ) : ZMod Q₂)
        rw [hne']
        push_cast
        ring
      show (((W ω).val : ℤ)) = ((W' ω).val : ℤ)
      rw [h_step_hyp_848]
  have prod_prop_lem : dist (J₂.Y W ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y W' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
      20 * S.e + 20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T :=
    by
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h_step_hyp_30140
  have hd : dist (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y W' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤
      70 * S.e + 20 * coreArithmeticDef_620 (2 * ((q : ℝ) / Q) + 2 * S.τ) S.T := by
    have := dist_triangle (J.Y V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (J₂.Y W ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
      (J₂.Y W' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
    rw [dist_comm] at hunit
    linarith
  have hXD : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X D) := (convex_measure_iff_lem_102).2 ⟨hX, hD,
    (h_le_hyp_12454.mono (fun _ _ h => h) (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.2)).symm⟩
  have h_step_hyp_14834 : Indep B (mvpoly_poly_eq_lem_28 D X) := (Indep.convex_measure_eq_lem_18 h_le_hyp_12454 h_step_hyp_35438).2
  have h_step_hyp_48646 : Indep B (mvpoly_poly_eq_lem_28 X D) := h_step_hyp_14834.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩)
  have hU : MatrixLinearNs1134 fun ω => (B ω, X ω, D ω) := (convex_measure_iff_lem_102).2 ⟨hB, hXD, h_step_hyp_48646⟩
  have matrix_eq_lem_2288 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B X) (J.Y V) := ConvexMeasureConeNs2.mono (J.fix V hV) h_step_hyp_47076
  have h_eq_hyp_2346 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B₂ X) (J₂.Y W') := ConvexMeasureConeNs2.mono (J₂.fix W' hW') (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [W', mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h.1, h.2])
  have h_step_hyp_15028 := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_lem_86 w.A hU (fun b : ZMod Q => (((b.val : ℕ)) : ZMod Q₂))
    (J.mean V hV) matrix_eq_lem_2288 (J₂.mean W' hW') h_eq_hyp_2346 hd hip
  have h_le_hyp_3870 : H B = Real.log Q := by rw [MatrixLinearNs1134.H hB, ZMod.card]
  rw [h_le_hyp_3870] at h_step_hyp_15028
  exact ⟨h_step_hyp_43188, h_step_hyp_15028.2.1⟩

end ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs2054
