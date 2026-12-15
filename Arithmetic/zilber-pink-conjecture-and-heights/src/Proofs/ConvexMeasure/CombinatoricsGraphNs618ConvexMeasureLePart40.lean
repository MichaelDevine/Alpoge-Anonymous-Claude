module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe484
public import Proofs.ConvexMeasure.AnalyticZeroFreeCardLe970
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SqrtAbsLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure870

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {PolynomialRingsNs2078 : WittSubspaceNs1120 D} {n : ℕ}
  {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CombinatoricsGraphNs16}
  {G : Subgroup convexMeasureDef_312} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_eq_hyp_66 ζ : ℝ}

theorem convex_measure_le_lem_2028 (F : ConvexMeasureNs2056 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_eq_hyp_66 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x) :
    dist (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120
        ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have prop_fld_1940 := F.prop_fld_1940
  let c : Fin k → OnePoint (ZMod p) := fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, primeDef_26 p Y H' G (x j) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (c j) := fun j => rfl
  have h_inj_hyp_346 : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have h_step_hyp_34420 : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact h_inj_hyp_346 h.choose_spec
  have h_mem_hyp_3030 : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [h_step_hyp_34420]
  let z : OnePoint (ZMod p) → W.M.F := fun u => zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → towerBound → ZMod (p ^ n) :=
    fun u o => h_step_hyp_41600 o + ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (zmod_le_lem_86 F (x (jx u))).choose
  let B : OnePoint (ZMod p) → WittSubspaceNs122 := fun u => ⟨((x (jx u)).2 : convexMeasureDef_312), I₀⟩
  have h_step_hyp_26934 : ∀ s, (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 s =
      (zmodDef_324 N z).convex_measure_eq_lem_120 s := by
    intro s
    unfold IsConvexMeasureExistsPred76 zmodDef_324
    rw [convex_measure_eq_lem_6696, convex_measure_eq_lem_6696]
    have h_eq_hyp_1912 : N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) = Finset.univ.image (primeDef_26 p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [h_eq_hyp_1912]
    apply convex_measure_eq_zero_lem_892
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176
    have h : ∃ j', primeDef_26 p Y H' G (x j') = (primeDef_26 p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective (c j), z, h_step_hyp_34420]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x) = norm_integral_eq_of_measurable_lem (zmodDef_324 N z) := by
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (zmodDef_324 N z) ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      h_step_hyp_26934]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ h_inj_hyp_346]
    simp
  have h_le_hyp_7664 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.card_le_fld_18]
    exact_mod_cast h1
  have hNN : Disjoint N (IsZmodPrimeLePred p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have h_step_hyp_46502 : b = ((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact CombinatoricsGraphNs822.zmod_prop_lem_28 F.prop_fld_1074 h_le_hyp_7664 F.prop_fld_782 (x j).1 (h_step_hyp_46502 ▸ hb)
  have hF : ∀ u ∈ N, ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 u (L u) ((fun _ => h_zmod_hyp_8) u) := by
    intro u hu
    have := zmod_eq_lem_272 h_step_hyp_41600 h_zmod_hyp_8 (CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x (jx u)).1)
    rwa [show (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from h_mem_hyp_3030 u hu] at this
  have hy : ∀ u ∈ N, ConvexMeasureNs956 (y u) := fun u _ => (zmod_le_lem_86 F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂
      primeZmodDef_20 PolynomialRingsNs2078 n om ((fun _ => h_zmod_hyp_8) u)) ⊞₂ y u) ⊞₂ (CoreArithmeticNs2462.mvpolyPolyDef_720 e).toNNReal • (B u).mvpoly_poly_eq_lem_14 W)) ≤ t * η :=
    fun u _ => (zmod_le_lem_86 F (x (jx u))).choose_spec.2
  have h_le_hyp_6070 : η ≤ 1 := by linarith [F.prop_fld_1328, F.hδ1, F.hη, F.val_fld_4128, F.val_fld_4130, F.prop_fld_1140]
  have hε₀ : 0 ≤ ε₁ := F.val_fld_4130.trans F.prop_fld_1140
  have hε₁ : ε₁ ≤ 1 := by linarith [F.prop_fld_1328, F.hδ1, F.hη, F.val_fld_4128]
  have h_le_hyp_9894 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := sqrt_abs_le_lem_2 PolynomialRingsNs2078 F.hyps F.deriv_norm_eventually_lem F.T hN hNN L (fun _ => h_zmod_hyp_8) hF y hy B z F.hη h_le_hyp_6070 hz (M := 36 * M ^ 4) h_le_hyp_9894
    (convex_measure_le_lem_4206 F) hε₀ hε₁ F.val_fld_4130 F.prop_fld_1140
  rw [convex_measure_prop_lem_870, zmod_eq_lem_1116, ← h_step_hyp_26934, ← h_step_hyp_16176] at hl
  have val_fld_4140 : 0 < lam := by
    rw [F.hyps.log_abs_sum_mem_lem_4]
    have := F.hyps.convex_measure_le_lem_750
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have h_ne_zero_hyp_608 : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr val_fld_4140).ne'
  have hP : primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8 =
      lam.toNNReal⁻¹ • (lam.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8)) := by
    rw [smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_608, one_smul]
  rw [hP, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, Real.coe_toNNReal _ val_fld_4140.le]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G)
        (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
        (lam.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * polynomial_rings_mem_of_mvpoly_poly_lem_170

open Classical in
theorem convex_measure_le_lem_2886 [NeZero H'] (F : ConvexMeasureNs2056 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_eq_hyp_66 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x then
        dist (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
          (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have prop_fld_1940 := F.prop_fld_1940
  have val_fld_4140 : 0 < lam := by
    rw [F.hyps.log_abs_sum_mem_lem_4]
    have := F.hyps.convex_measure_le_lem_750
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have polynomial_rings_eq_lem_1442 : 0 ≤ η + ε₁ := by linarith [F.hη, F.val_fld_4130, F.prop_fld_1140]
  have matrix_linear_exists_lem_288 : ∀ x : Fin k → (Bool × Fin H') × G,
      (if IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x then
        dist (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120
          ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x then
        norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact convex_measure_le_lem_2028 F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) polynomial_rings_eq_lem_1442
  refine (Finset.expect_le_expect fun x _ => matrix_linear_exists_lem_288 x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (convex_measure_le_lem_3400 F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.prop_fld_1244]
  have h_le_hyp_7078 : η + ε₁ ≤ δ := by nlinarith [F.prop_fld_1328, F.hη, F.val_fld_4128, F.prop_fld_1244]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.prop_fld_972
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have h_le_hyp_9894 : 0 ≤ M ^ 4 := by positivity
  have val_fld_5182 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg h_le_hyp_9894 (F.prop_fld_1244.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * polynomial_rings_mem_of_mvpoly_poly_lem_170
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (h_le_hyp_7078.trans hX) h_le_hyp_9894
  nlinarith

theorem convex_measure_le_lem_244 (F : ConvexMeasureNs2056 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_eq_hyp_66 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
      (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) ≤ 20 * M ^ 2 := by
  classical
  have val_fld_4140 : 0 < lam := by
    rw [F.hyps.log_abs_sum_mem_lem_4]
    have := F.hyps.convex_measure_le_lem_750
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.convex_measure_le_lem_750
  have hM := F.hM
  have h_step_hyp_26934 : norm_integral_eq_of_measurable_lem ((IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120
      ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) ≤ k * (8 * t * M ^ 2) := by
    unfold IsConvexMeasureExistsPred76
    rw [convex_measure_eq_lem_6696]
    refine (sum_le_lem_898 p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact convex_measure_le_lem_1794 F _
      · rw [convex_measure_iff_lem_362]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h_eq_hyp_6180 := dist_triangle (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G)
    (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) 0
    (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8)
  rw [dist_comm 0] at h_eq_hyp_6180
  have h1 : dist (lam.toNNReal⁻¹ • (IsConvexMeasureExistsPred76 p (primeDef_26 p Y H' G)
      (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' I₀ G) x).convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) 0 ≤ 8 * M ^ 2 := by
    change norm_integral_eq_of_measurable_lem _ ≤ _
    rw [convex_measure_eq_lem_6884, NNReal.coe_inv, Real.coe_toNNReal _ val_fld_4140.le]
    have h_dvd_hyp_98 : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.log_abs_sum_mem_lem_4]
      have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * norm_integral_eq_of_measurable_lem _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := h_dvd_hyp_98
  have h2 : dist (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_338 e om) h_zmod_hyp_8) 0 ≤ 6 * M ^ 2 := convex_measure_le_lem_1344 F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end AnalyticZeroFree
