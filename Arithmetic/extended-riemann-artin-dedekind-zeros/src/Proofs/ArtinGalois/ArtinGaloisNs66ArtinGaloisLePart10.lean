module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs276IntegrableEq132
public import Proofs.ArtinGalois.ArtinGaloisNs2354ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs316LogLe722
public import Proofs.ArtinGalois.ArtinGaloisNs248ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)

variable {D}

theorem artin_galois_le_lem_948 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mvpolyPolyProdDef_8 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (D.IsConvexMeasureExistsPred2 v) (t • D.CoreArithmeticNs2796 fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) D.polynomialRingsDef_44 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.prop_fld_1388
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := D.exp_eventually_lem_18.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_exp_hyp_66 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.sum_le_lem_802
  have h_eq_hyp_1366 : IsConvexMeasureEqPred184 (w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U (.inr D.MatrixLinearNs2022.j))) D.MatrixLinearNs2022.T₁ := fun o o' h => by
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058]; rw [D.MatrixLinearNs2022.prop_fld_922 D.MatrixLinearNs2022.j o o' h]
  obtain ⟨h_step_hyp_48668, _, _, core_arithmetic_eq_lem_21894⟩ := ArtinGaloisNs248.artin_galois_le_of_log_exp_lem w p D.MatrixLinearNs2022.X D.MatrixLinearNs2022.T₀ D.MatrixLinearNs2022.T₁ D.MatrixLinearNs2022.deriv_norm_eventually_lem D.MatrixLinearNs2022.val_fld_5894.2
    D.MatrixLinearNs2022.val_fld_4334 D.MatrixLinearNs2022.card_le_fld_22 (w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U (.inr D.MatrixLinearNs2022.j))) h_eq_hyp_1366
  have h_step_hyp_21332 : MatrixLinearNs1134 (fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) := (core_arithmetic_eq_lem_21894 (D.ul v)).1
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_tot_deg_le_hyp_6 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos val_fld_4070 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.MatrixLinearNs2022.val_fld_5894.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_tot_deg_le_hyp_6 D.MatrixLinearNs2022.val_fld_4334 (by positivity) (Real.exp_pos _).le
  have diff_on_diff_exists_lem_8 := ArtinGaloisNs316.log_le_lem_722 hT (NumberField.house_nonneg _) (D.inf_place_exp_le_lem_6 v)
  have hκ : card_abs_prod_le_lem (fun o => (fun z : convexMeasureDef_696 w.D N × h_step_hyp_47426 => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o) ≠
      D.MatrixLinearNs2022.V none o + D.ul v * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := ArtinGaloisNs2354.polynomial_rings_ne_zero_of_card_lem D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      IsConvexMeasureEqPred184 (D.MatrixLinearNs2022.U γ) fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.MatrixLinearNs2022.prop_fld_1116 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_step_hyp_37684, hyc⟩ := D.cur.prop_fld_1622 (D.ul v) (D.off v) diff_on_diff_exists_lem_8 D.lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D N × h_step_hyp_47426) hcard
    _ h_step_hyp_21332 (fun z => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [ConvexMeasureNs276.convex_measure_eq_lem_7406 D] at hyc
  have hg₀ : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul v)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul v)).map p.1.ι = matrixDef_26 (D.IsConvexMeasureExistsPred2 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26, ArtinGaloisNs750.IsConvexMeasureExistsPred2]
  exact ArtinGaloisNs316.artin_galois_prop_of_matrix_det_lem D (D.IsConvexMeasureExistsPred2 v) _ hg₀ hgx _ h_step_hyp_21332.1 D.mvpolyPolyProdDef_8 y hyI h_step_hyp_37684 hyc (D.ord v _) t ht

theorem matrix_linear_eq_zero_lem_292 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.prop_fld_1388
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := D.exp_eventually_lem_18.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_exp_hyp_66 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.sum_le_lem_802
  obtain ⟨hX, -, -⟩ := convex_measure_iff_lem_102.1 D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_tot_deg_le_hyp_6 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos val_fld_4070 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.MatrixLinearNs2022.val_fld_5894.2
    exact h_tot_deg_le_hyp_6.trans (Real.exp_le_exp.2 (by linarith))
  have diff_on_diff_exists_lem_8 := ArtinGaloisNs316.log_le_lem_722 hT (NumberField.house_nonneg _) (D.inf_place_exp_le_lem_6 D.c₀)
  have hκ : card_abs_prod_le_lem (fun o => (fun z : convexMeasureDef_696 w.D N => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z) (D.MatrixLinearNs2022.X o) ≠
      D.MatrixLinearNs2022.V none o + D.ul D.c₀ * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o h => h (by simp [D.val_fld_3358, ArtinGaloisNs2146.V, CombinatoricsGraphNs232.artinGaloisDef_1058]))]
    positivity
  obtain ⟨y, hyI, h_step_hyp_37684, hyc⟩ := D.cur.prop_fld_1622 (D.ul D.c₀) (D.off D.c₀) diff_on_diff_exists_lem_8 D.lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D N) hcard
    D.MatrixLinearNs2022.X hX (fun z => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z) hκ ∅ (by simp) (by simp)
  rw [ConvexMeasureNs276.convex_measure_eq_lem_5456 D] at hyc
  have matrix_linear_exists_lem_288 : D.IsConvexMeasureExistsPred2 D.c₀ = ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by simp [ArtinGaloisNs750.IsConvexMeasureExistsPred2, D.val_fld_3358]
  have hg₀ : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul D.c₀)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul D.c₀)).map p.1.ι = matrixDef_26 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    rw [← matrix_linear_exists_lem_288]; ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26, ArtinGaloisNs750.IsConvexMeasureExistsPred2]
  have hOr : S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 (D.IsConvexMeasureExistsPred2 D.c₀) (2 * IsArtinGaloisEqPred842 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [matrix_linear_exists_lem_288] at hOr
  exact ArtinGaloisNs316.artin_galois_prop_of_matrix_det_lem D _ _ hg₀ hgx D.MatrixLinearNs2022.X hX.1 D.sumDef_244 y hyI h_step_hyp_37684 hyc hOr t ht

end ArtinGaloisNs750

end ArtinDedekindLSeries.ArtinGaloisNs66
