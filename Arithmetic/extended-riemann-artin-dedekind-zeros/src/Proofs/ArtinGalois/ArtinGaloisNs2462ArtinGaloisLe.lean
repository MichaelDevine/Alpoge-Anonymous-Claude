module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs2462
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)
theorem artin_galois_le_lem_1068 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, prop_fld_2202⟩, -, h_mem_hyp_1824⟩ := id ha
  obtain ⟨-, -, h_step_hyp_56812⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  obtain ⟨P, h_step_hyp_36616, hP⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists (CoreArithmeticNs3364.depth sc m).ω h_step_hyp_56812 (by norm_num)
  have h_eq_hyp_1160 : P ∈ sc.ω.S := h_step_hyp_36616
  rw [hn] at hP
  obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P h_eq_hyp_1160
  have hτ := sc.core_arithmetic_lt_lem_244
  have h_exp_le_hyp_114 : w.IsPrimeZmodPropPred2 P m (CoreArithmeticNs3364.depth sc m).τ E (fun _ => w.artinGaloisDef_1058 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) ≤ sc.e := hP E h_exp_le_hyp_114
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_eq_hyp_1160
  have h_step_hyp_16176 := w.combinatoricsGraphDef_32.log_card_le_lem_150 P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (h_mem_hyp_1824 p.2).1) (fun p μ _ => (h_mem_hyp_1824 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have h_step_hyp_26672 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) = norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := (w.artin_galois_eq_lem_10470 (hIn h_eq_hyp_1160) _).2
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ sc.e + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) := by
    rw [← h_step_hyp_26672]
    calc norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) = dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) 0 := rfl
      _ ≤ dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) +
          dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hT := sc.artin_galois_le_lem_1846
  have h_le_hyp_1674 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 25 with h | h
    · linarith
    · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_step_hyp_8564 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_eq_hyp_1160).2
  have h_log_le_hyp_12 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_log_hyp_12 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_hyp_49020
  have h_log_hyp_228 : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' h_log_hyp_12 h_log_le_hyp_12 (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_le_fld_60
  have core_arithmetic_prop_lem_2620 : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) h_log_hyp_228 (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_12) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact core_arithmetic_prop_lem_2620
  have hC : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := h_step_hyp_16176
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.tot_deg_le_lem_36]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs2462
