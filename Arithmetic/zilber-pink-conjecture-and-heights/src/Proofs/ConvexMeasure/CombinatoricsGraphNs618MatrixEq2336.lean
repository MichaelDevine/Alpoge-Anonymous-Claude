module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart9
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618BijZmodEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart36
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrix_eq_lem_2336 {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    matrixMatrixDef_262 K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_262]

private theorem convex_measure_prop_lem_1398 (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      matrixMatrixDef_262 L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_262, toF]

theorem convex_measure_prop_of_measurable_log_lem_4 (w : CombinatoricsGraphNs232 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {k : ℕ} (hk : 3 ≤ k)
    (primeZmodDef_58 : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_le_hyp_7330 : 2 * l < P)
    (h_step_hyp_47216 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : towerBound → convexMeasureDef_696 w.D q₀} {Y : towerBound → convexMeasureDef_696 w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : towerBound → ZMod ((P : ℕ) ^ 1), w.ConvexMeasureNs1418 P 1 τ E (w.artinGaloisDef_1058 β X) →
      dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → convexMeasureDef_312) (hg : ∀ v : Fin k, convex_measure_eq_lem_1760 (g v) X = w.zmodDef_188 β X fun o => -((v : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)
    (E : w.ArtinGaloisNs1830 k) (h_eq_hyp_752 : ∀ v, E.z v = g v • z) (h_le_hyp_1616 : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (h_le_hyp_1800 : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (h_step_hyp_58940 : ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P hP) E' →
      dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1)
    {E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (h_eq_hyp_4374 : ∀ v : ℕ, v < k → w.ConvexMeasureNs1418 P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => -(v : 𝓞 L) * w.artinGaloisDef_1058 β Y o))) :
    dist (w.zmodZmodDef P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))).matrix_linear_eq_lem_3254))
        (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₁) ⊞₂
          w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have h_step_hyp_48650 : ∀ x : w.W.M.F, w.zmodZmodDef P x = (w.res (w.convexMeasureDef_482 P hP)).primeDef_126 x := fun x => by
    simp only [CombinatoricsGraphNs232.zmodZmodDef, dif_pos hP]; rfl

  have h_step_hyp_20370 : ∀ (t : ℝ≥0) (x : w.W.M.F), w.zmodZmodDef P (t • x) = t • w.zmodZmodDef P x := fun t x => by
    rw [h_step_hyp_48650, h_step_hyp_48650]; exact (w.res (w.convexMeasureDef_482 P hP)).convex_measure_eq_lem_6320 t x
  have h_step_hyp_10842 : ∀ x : w.W.M.F, w.zmodZmodDef P x.matrix_linear_eq_lem_3254 = (w.zmodZmodDef P x).matrix_linear_eq_lem_3254 := fun x => by
    rw [h_step_hyp_48650, h_step_hyp_48650]; exact (w.res (w.convexMeasureDef_482 P hP)).core_arithmetic_eq_zero_lem_838 x
  have h_step_hyp_39270 : ∀ x x' : w.W.M.F, dist (w.zmodZmodDef P x) (w.zmodZmodDef P x') ≤ dist x x' := fun x x' => by
    rw [h_step_hyp_48650, h_step_hyp_48650]; exact (w.res (w.convexMeasureDef_482 P hP)).core_arithmetic_le_of_prime_lem_46 x x'
  have h_step_hyp_28232 : ∀ x x' : w.W.M.F, tensorLiouvilleDef_126 x x' ≤ tensorLiouvilleDef_126 (w.zmodZmodDef P x) (w.zmodZmodDef P x') := fun x x' => by
    rw [h_step_hyp_48650, h_step_hyp_48650]; exact (w.res (w.convexMeasureDef_482 P hP)).convex_measure_le_lem_922 x x'
  have h_step_hyp_37240 : ∀ x : w.W.M.F, norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = norm_integral_eq_of_measurable_lem x := fun x => by
    rw [h_step_hyp_48650]; exact ((w.res (w.convexMeasureDef_482 P hP)).convex_measure_eq_lem_1674 x).2
  set c := w.combinatoricsGraphDef_32.core P
  set D := w.combinatoricsGraphDef_32.digits P
  set F : ℝ → ℝ≥0 := core_arithmetic_prop_lem_2 P f with h_step_hyp_33128
  have h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.matrix_linear_mem_lem_64.1 P
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by linarith
  have h_eq_hyp_7010 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ h_ne_zero_hyp_608.le
  have h_le_hyp_6994 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have h_eq_hyp_1120 : Measurable F := convex_measure_le_of_measurable_lem_50 h_step_hyp_47430 hfm
  have h_finite_hyp_214 : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast h_le_hyp_6994 μ) (hfl μ)
  have h_le_hyp_7648 : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast h_le_hyp_6994 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ h_le_hyp_6994 μ) bot_le)
  have h_step_hyp_11026 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, h_eq_hyp_7010]; exact h_finite_hyp_214 μ
  have h_step_hyp_12104 : ConvexMeasureNs1140 (P : ℕ) F := convex_measure_prop_of_measurable_lem_114 h_eq_hyp_1120 h_step_hyp_11026
  have h_mem_hyp_4246 : ConvexMeasureNs1140 (P : ℕ) (convex_measure_eq_lem_5644 k F) :=
    convex_measure_prop_of_measurable_lem_114 (measurable_le_lem_32 k h_eq_hyp_1120) fun μ => le_trans (convex_measure_eq_zero_lem_1002 k F μ) (h_step_hyp_11026 μ)
  have h_poly_hyp_56 : ConvexMeasureNs1140 (P : ℕ) (F - convex_measure_eq_lem_5644 k F) :=
    convex_measure_prop_of_measurable_lem_114 (h_eq_hyp_1120.sub (measurable_le_lem_32 k h_eq_hyp_1120)) fun μ => le_trans tsub_le_self (h_step_hyp_11026 μ)
  set e₁ : towerBound → ZMod (P : ℕ) := fun ω => zmodZmodDef_58 (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * zmodZmodDef_58 (P : ℕ) 0 (E₂ ω)
  set e₂ : towerBound → ZMod (P : ℕ) := zmodZmodDef_58 (P : ℕ) 0 ∘ E₂
  have hd : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 (P : ℕ) 0 ∘ E₁) e₂) := matrix_linear_eq_lem_556 hE
  have he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) := core_arithmetic_eq_lem_11714 hd _
  have hint' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (w.zmodZmodDef P (E.z v)) R := fun v => by
    rw [h_step_hyp_48650]; exact (w.res (w.convexMeasureDef_482 P hP)).core_arithmetic_eq_lem_15428 (h_le_hyp_1800 v ▸ E.int v)
  set E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k :=
    ConvexMeasureNs64.injDef_72 (ConvexMeasureNs64.inj_eq_lem_146 (PrimeZmodPrimeStruct P) (P : ℕ) primeZmodDef_58) (fun v => w.zmodZmodDef P (E.z v)) R hint'
  have h_step_hyp_26672 : E.ArtinGaloisNs1788 (w.convexMeasureDef_482 P hP) E' := by
    refine ⟨fun v => ?_, fun v => h_step_hyp_48650 _, funext fun v => (h_le_hyp_1800 v).symm⟩
    show matrixMatrixDef_262 (PrimeZmodPrimeStruct P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.submoduleZmodDef_2 v).map (w.convexMeasureDef_482 P hP).1.ι
    rw [h_le_hyp_1616 v]
    exact matrix_eq_lem_2336 _ v
  have h_step_hyp_36804 : ∀ v, E'.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_step_hyp_18892, h_step_hyp_15664⟩ := h_step_hyp_58940 E' h_step_hyp_26672
  have hloc : ∀ v : ℕ, Loc (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => -(v : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) := fun v =>
    (hX.mvpoly_poly_eq_lem_28 hY).comp (fun x : convexMeasureDef_696 w.D q₀ × convexMeasureDef_696 w.D q' =>
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x.1 (-(v : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) x.2)))
  have witt_subspace_prop_lem_538 : ∀ v : Fin k, dist (E'.z v) (c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set PolynomialRingsNs216 : towerBound → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have h_step_hyp_55882 := h_eq_hyp_4374 v v.2
    have h_zmod_eq_hyp_24 : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = zmodZmodDef_58 (P : ℕ) 0 ∘ PolynomialRingsNs216 := by
      funext ω
      simp only [e₁, e₂, PolynomialRingsNs216, Function.comp, zmod_eq_lem_470]
      push_cast
      ring
    have h_mem_hyp_4184 : MatrixLinearNs1134 (zmodZmodDef_58 (P : ℕ) 0 ∘ PolynomialRingsNs216) := combinatorics_graph_subset_lem_4 h_step_hyp_55882.1
    have h_step_hyp_50384 : w.ConvexMeasureNs1418 P 1 τ (convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216) (w.artinGaloisDef_1058 β X) := by
      have h1 := h_step_hyp_55882.convex_measure_eq_lem_1760 (hloc v) (g v)⁻¹
      have h2 : convex_measure_eq_lem_1760 (g v)⁻¹ (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => -((v : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) = w.artinGaloisDef_1058 β X := by
        rw [← hg v]
        funext ω
        simp only [convex_measure_eq_lem_1760, CombinatoricsGraphNs232.artinGaloisDef_1058, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_step_hyp_50300 : w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (zmodZmodDef_58 (P : ℕ) 0 ∘ convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216) =
        l.toNNReal • w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216) := by
      have hU : MatrixLinearNs1134 (zmodZmodDef_58 (P : ℕ) 0 ∘ convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216) := combinatorics_graph_subset_lem_4 h_step_hyp_50384.1
      unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
      rw [measurable_mem_lem_2, D.smul h_step_hyp_12104 hU, c.convex_measure_eq_zero_lem_566, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_zmod_eq_hyp_24]
    show dist (w.zmodZmodDef P (E.z v)) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (zmodZmodDef_58 (P : ℕ) 0 ∘ PolynomialRingsNs216)) ≤ l * f₀ + 2
    rw [h_eq_hyp_752 v]
    rw [w.convex_measure_eq_of_prime_zmod_lem_18 P hP (g v) z h_step_hyp_12104 h_mem_hyp_4184]
    calc dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (zmodZmodDef_58 (P : ℕ) 0 ∘ convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216))
        ≤ dist (w.zmodZmodDef P z) (w.zmodZmodDef P (l.toNNReal • y)) +
            dist (w.zmodZmodDef P (l.toNNReal • y)) (w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P f (zmodZmodDef_58 (P : ℕ) 0 ∘ convex_measure_eq_lem_1760 (g v)⁻¹ PolynomialRingsNs216)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (h_step_hyp_39270 z _) hz
          · rw [h_step_hyp_20370, h_step_hyp_50300]
            refine (le_of_eq (CoreArithmeticNs3666.convex_measure_eq_zero_lem ..)).trans ?_
            rw [h_eq_hyp_7010]
            exact mul_le_mul_of_nonneg_left (hy _ h_step_hyp_50384) h_ne_zero_hyp_608.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := integral_le_of_measurable_lem_6 h_step_hyp_47430 hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 (((s : ℤ) : L), ((1 : ℤ) : L)))
    with h_step_hyp_46598
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), 1)) ≤ 1 := by
    simpa [h] using h_step_hyp_18892
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P), 1)) ≤ 1 := fun v => by
    simpa [h] using h_step_hyp_15664 v
  obtain ⟨hA, hB⟩ := convex_measure_prop_of_log_prime_lem_4 c D hk primeZmodDef_58 h_step_hyp_12104 hl hδ h_finite_hyp_214 h_le_hyp_7648 hFs hf2 h_step_hyp_47216 he (fun v => E'.z v) E' rfl
    h_step_hyp_36804 witt_subspace_prop_lem_538 (Q : ℤ) h hQ' hv'
  have hoff : E.MatrixLinearNs2764 (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine ConvexMeasureNs64.matrix_linear_prop_lem_318 E.toData2 (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, h_le_hyp_1616 v]
      exact convex_measure_prop_lem_1398 v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have h_step_hyp_7738 : w.zmodZmodDef P (E.convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.matrixLinearDef_38 from rfl, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hoff]
  have val_fld_4958 : MatrixLinearNs1134 E₁ := convex_measure_eq_lem_6298 hE
  have polynomial_rings_le_lem_644 : MatrixLinearNs1134 E₂ := convex_measure_eq_lem_7358 hE
  refine ⟨?_, ?_⟩
  · have h_step_hyp_63258 : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) h_step_hyp_63258
    have h_step_hyp_27402 : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = zmodZmodDef_58 (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [h_step_hyp_27402] at hA1
    set T' := c.convexMeasureDef_4 (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k F) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₁) ⊞₂ D.zmod_eq_of_measurable_lem_2 (F - convex_measure_eq_lem_5644 k F) e₂) with h_step_hyp_27412
    have hc1 : core_arithmetic_prop_lem_2 (P : ℕ) (convex_measure_eq_lem_5644 k f) = convex_measure_eq_lem_5644 k F := by
      simp only [F, core_arithmetic_prop_lem_2, convex_measure_eq_lem_4838]
    have norm_le_lem_26 : core_arithmetic_prop_lem_2 (P : ℕ) (fun μ => f μ - convex_measure_eq_lem_5644 k f μ) = F - convex_measure_eq_lem_5644 k F := by
      funext μ
      simp only [F, core_arithmetic_prop_lem_2, convex_measure_eq_lem_4838, Pi.sub_apply]
      by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₁) ⊞₂
        w.combinatoricsGraphDef_32.zmod_eq_of_measurable_lem_2 P (fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmod_eq_of_measurable_lem_2
      rw [measurable_mem_lem_2, measurable_mem_lem_2, hc1, norm_le_lem_26, D.smul h_mem_hyp_4246 (combinatorics_graph_subset_lem_4 val_fld_4958), D.smul h_poly_hyp_56 (combinatorics_graph_subset_lem_4 polynomial_rings_le_lem_644), c.convex_measure_eq_zero_lem_566,
        c.convex_measure_eq_zero_lem_566, h_step_hyp_27412, c.convex_measure_eq_lem_510, CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    have : c.W'.IsDense := c.dense
    have h_eq_hyp_8354 : T'.integrable_integral_eq_of_tendsto_lem = 0 := by
      rw [h_step_hyp_27412, (c.convex_measure_eq_lem_6380 _).2]
      exact ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 (D.convex_measure_eq_lem_1910 h_mem_hyp_4246) (D.convex_measure_eq_lem_1910 h_poly_hyp_56) hd)
    have h_eq_zero_hyp_160 : (l.toNNReal⁻¹ • T').integrable_integral_eq_of_tendsto_lem = 0 := by
      rw [FilteredRingGrading.integral_le_lem_12, h_eq_hyp_8354, mul_zero]
    have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 ((w.A.res P).M.Sub Unit) = 1 := by
      rw [ConvexMeasureNs826.sum_mem_lem_2074]
      exact (w.A.res P).mass
    erw [hT]
    rw [h_step_hyp_10842, h_step_hyp_20370, h_step_hyp_7738]
    have core_arithmetic_exists_lem_758 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_le_hyp_14200 : l.toNNReal ≠ 0 := by simp; linarith
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).matrix_linear_eq_lem_3254) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (abs_le_lem_1176 h_sum_hyp_258 _ h_eq_zero_hyp_160).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [polynomial_rings_eq_of_mvpoly_poly_lem_560]; erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, h_eq_hyp_7010, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_eq_of_measurable_lem_8 h_step_hyp_47430 k hfm hfl hsupp h_le_hyp_7330
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, tensorLiouvilleDef_126 (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ tensorLiouvilleDef_126 (w.zmodZmodDef P (E.z v)) (w.zmodZmodDef P ((E.h w.W.mass).convex_measure_eq_lem_120 _))
        exact h_step_hyp_28232 _ _
    have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (((Q : ℤ) : L), ((1 : ℤ) : L))) = norm_integral_eq_of_measurable_lem (h Q) := by
      rw [← h_step_hyp_7738, h_step_hyp_37240]
    have h_eq_hyp_6194 : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have val_fld_2436 : ∑ v : Fin k, tensorLiouvilleDef_126 (E'.z v) (h (-((v : ℕ) : ℤ))) - norm_integral_eq_of_measurable_lem (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [h_step_hyp_16176]
    linarith

end AnalyticZeroFree.Field.Quantitative
