module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart3
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem convex_measure_prop_lem_1072 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨matrix_linear_mem_lem_2736, ⟨A, hA⟩, h_step_hyp_46332, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, h_step_hyp_7734, hzb⟩ := hb
  refine ⟨fun j => (matrix_linear_mem_lem_2736 j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (h_step_hyp_46332 j μ) (h_step_hyp_7734 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem convex_measure_prop_lem_784 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem convex_measure_prop_lem_1004 {a b : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (hb : matrixLinearDef_1292.CoreArithmeticNs2604 b) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem convex_measure_prop_lem_564 {a : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem convex_measure_le_lem_2696 {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem log_le_lem_168 {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_prime_mem_hyp_6 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have h_norm_hyp_30 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have h_le_hyp_3986 : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem zmod_mem_lem_52 (u : w.A.M.F) : core_arithmetic_prop_lem_1546 Finset.univ (fun _ : Unit => u) = u := by
  unfold core_arithmetic_prop_lem_1546
  simp [convex_measure_eq_lem_2852]

private theorem convex_measure_eq_of_zmod_lem_656 {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (hX' : MatrixLinearNs1134 X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ absDef_476 w.A X') (hc : c ∈ absDef_476 w.A X') (ha : ConvexMeasureConeNs2 Z a)
    (hd : ConvexMeasureConeNs2 Z d) : tensorLiouvilleDef_126 (b ⊞₂ a) (c ⊞₂ d) = tensorLiouvilleDef_126 b c + tensorLiouvilleDef_126 a d := by
  have hF : CombinatoricsGraphNs454 (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => core_arithmetic_mem_lem_642 w.A X') (fun _ y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [zmod_mem_lem_52] using h


private theorem convex_measure_eq_of_zmod_lem_278 {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (hX' : MatrixLinearNs1134 X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (artinGaloisDef_92 : B ∈ absDef_476 w.A X') (mvpoly_poly_coeff_le_lem_92 : C ∈ absDef_476 w.A X') (coreArithmeticDef_1330 : ConvexMeasureConeNs2 Z A)
    (mvpolyPolyDerivDef_68 : ConvexMeasureConeNs2 Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ absDef_476 w.A X' := (core_arithmetic_mem_lem_642 w.A X').box _ artinGaloisDef_92 _ mvpoly_poly_coeff_le_lem_92
  have IsCoreArithmeticEqPred1338 : ConvexMeasureConeNs2 Z (A ⊞₂ D) := ConvexMeasureNs1908.convex_measure_eq_lem_178 coreArithmeticDef_1330 mvpolyPolyDerivDef_68
  rw [convex_measure_eq_lem_5090 A B]
  have h_step_hyp_32372 : tensorLiouvilleDef_126 (B ⊞₂ A) (C ⊞₂ D) = tensorLiouvilleDef_126 B C + tensorLiouvilleDef_126 A D := convex_measure_eq_of_zmod_lem_656 hX' hI artinGaloisDef_92 mvpoly_poly_coeff_le_lem_92 coreArithmeticDef_1330 mvpolyPolyDerivDef_68
  have h_step_hyp_25446 : tensorLiouvilleDef_126 (B ⊞₂ A) (B ⊞₂ A) = tensorLiouvilleDef_126 B B + tensorLiouvilleDef_126 A A := convex_measure_eq_of_zmod_lem_656 hX' hI artinGaloisDef_92 artinGaloisDef_92 coreArithmeticDef_1330 coreArithmeticDef_1330
  have h_step_hyp_35394 : tensorLiouvilleDef_126 (C ⊞₂ D) (C ⊞₂ D) = tensorLiouvilleDef_126 C C + tensorLiouvilleDef_126 D D := convex_measure_eq_of_zmod_lem_656 hX' hI mvpoly_poly_coeff_le_lem_92 mvpoly_poly_coeff_le_lem_92 mvpolyPolyDerivDef_68 mvpolyPolyDerivDef_68
  have h_step_hyp_13140 : tensorLiouvilleDef_126 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      tensorLiouvilleDef_126 (B ⊞₂ C) (B ⊞₂ C) + tensorLiouvilleDef_126 (A ⊞₂ D) (A ⊞₂ D) := convex_measure_eq_of_zmod_lem_656 hX' hI cN cN IsCoreArithmeticEqPred1338 IsCoreArithmeticEqPred1338
  have h_step_hyp_11790 : tensorLiouvilleDef_126 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = tensorLiouvilleDef_126 (B ⊞₂ C) B + tensorLiouvilleDef_126 (A ⊞₂ D) A :=
    convex_measure_eq_of_zmod_lem_656 hX' hI cN artinGaloisDef_92 IsCoreArithmeticEqPred1338 coreArithmeticDef_1330
  have h_step_hyp_35750 : tensorLiouvilleDef_126 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = tensorLiouvilleDef_126 (B ⊞₂ C) C + tensorLiouvilleDef_126 (A ⊞₂ D) D :=
    convex_measure_eq_of_zmod_lem_656 hX' hI cN mvpoly_poly_coeff_le_lem_92 IsCoreArithmeticEqPred1338 mvpolyPolyDerivDef_68
  have hRT := CoreArithmeticNs3666.convex_measure_le_lem_3684 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := CoreArithmeticNs3666.convex_measure_le_lem_3988 B C
  have convexMeasureDef_254 := CoreArithmeticNs3666.convex_measure_le_lem_3988 A D
  have matrix_linear_mem_lem_2576 := CoreArithmeticNs3666.convex_measure_le_lem_3988 (B ⊞₂ A) (C ⊞₂ D)
  have core_arithmetic_le_lem_4728 := CoreArithmeticNs3666.convex_measure_le_lem_3684 B B C
  have core_arithmetic_le_lem_2850 := CoreArithmeticNs3666.convex_measure_le_lem_3684 C B C
  have core_arithmetic_le_lem_3670 := CoreArithmeticNs3666.convex_measure_le_lem_3684 A A D
  have core_arithmetic_le_lem_3792 := CoreArithmeticNs3666.convex_measure_le_lem_3684 D A D
  have linear_recurrence_eq_lem_486 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (B ⊞₂ C) B
  have linear_recurrence_eq_lem_500 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (B ⊞₂ C) C
  have linear_recurrence_eq_lem_320 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (A ⊞₂ D) A
  have linear_recurrence_eq_lem_844 := CoreArithmeticNs3666.convex_measure_eq_lem_500 (A ⊞₂ D) D
  have linear_recurrence_eq_lem_372 := CoreArithmeticNs3666.convex_measure_eq_lem_500 C B
  have core_arithmetic_le_of_matrix_zmod_lem := CoreArithmeticNs3666.convex_measure_eq_lem_500 D A
  have core_arithmetic_eq_lem_21820 := CoreArithmeticNs3666.convex_measure_eq_lem_500 ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (B ⊞₂ A)
  have s2 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (C ⊞₂ D)
  have witt_subspace_eq_lem_2272 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have witt_subspace_eq_lem_3180 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (B ⊞₂ C)
  have witt_subspace_le_lem_560 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (A ⊞₂ D)
  have core_arithmetic_eq_lem_5898 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 A
  have val_mem_lem_44 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 B
  have h_eq_hyp_2210 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 C
  have h_eq_hyp_860 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem convex_measure_le_of_zmod_lem_64 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p} {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)} {ζ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g)}
    (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) {Z : towerBound → ZMod q} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    dist (h_step_hyp_56660.Y Z ⊞₂ h_step_hyp_46960.Y Z) (ζ.Y Z) ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.convex_measure_eq_lem_2594
  obtain ⟨submoduleDef_184, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have core_arithmetic_eq_lem_3370 := convex_measure_prop_lem_784 sg (1 - lam)
  have h_eq_hyp_7044 := convex_measure_prop_lem_564 tg (1 - lam)
  have sum_eq_lem_2646 := convex_measure_prop_lem_1072 sp core_arithmetic_eq_lem_3370
  have tsum := convex_measure_prop_lem_1004 submoduleDef_184 h_eq_hyp_7044
  have S0 := H.abelian_heights_eq_lem_2442 p sp submoduleDef_184 hp
  have S1 := H.abelian_heights_eq_lem_2442 ((1 - lam) • g) core_arithmetic_eq_lem_3370 h_eq_hyp_7044 (fun j μ => by simpa using hcg j μ)
  have CoreArithmeticNs2740 := H.abelian_heights_eq_lem_2442 (p + (1 - lam) • g) sum_eq_lem_2646 tsum (fun j μ => by simpa using key j μ)
  have MatrixLinearNs2454 := H.abelian_heights_eq_lem_2442 ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (convex_measure_prop_lem_784 sum_eq_lem_2646 _)
    (convex_measure_prop_lem_564 tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact convex_measure_le_lem_2696 (hp j μ) (hcg j μ))
  have PolynomialRingsNs136 := H.abelian_heights_eq_lem_2442 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (convex_measure_prop_lem_784 (convex_measure_prop_lem_1072 sum_eq_lem_2646 sp) _) (convex_measure_prop_lem_564 (convex_measure_prop_lem_1004 tsum submoduleDef_184) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact convex_measure_le_lem_2696 (key j μ) (hp j μ))
  have MatrixLinearNs1934 := H.abelian_heights_eq_lem_2442 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (convex_measure_prop_lem_784 (convex_measure_prop_lem_1072 sum_eq_lem_2646 core_arithmetic_eq_lem_3370) _) (convex_measure_prop_lem_564 (convex_measure_prop_lem_1004 tsum h_eq_hyp_7044) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact convex_measure_le_lem_2696 (key j μ) (hcg j μ))
  have h_step_hyp_48100 : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans h_step_hyp_48100 H.polynomial_rings_exists_lem_300.1
  obtain ⟨Q, h_ne_zero_hyp_604, hQq, h_step_hyp_20778, h_log_le_hyp_132⟩ := log_le_lem_168 (q := q) val_fld_6406 H.polynomialRingsDef_220 H.exp_eventually_lem_18
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  obtain ⟨h_step_hyp_31718, h_step_hyp_43200⟩ := MatrixLinearNs2454.2.1
  obtain ⟨h_step_hyp_46562, h_step_hyp_6676⟩ := PolynomialRingsNs136.2.1
  obtain ⟨h_step_hyp_15858, h_step_hyp_916⟩ := MatrixLinearNs1934.2.1
  have h_step_hyp_47996 := ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_prop_of_log_lem_82 hQq h_log_le_hyp_132 H.polynomial_rings_exists_lem_300 (S0.1 Q h_step_hyp_20778 h_log_le_hyp_132).some (S1.1 Q h_step_hyp_20778 h_log_le_hyp_132).some
    (CoreArithmeticNs2740.1 Q h_step_hyp_20778 h_log_le_hyp_132).some (MatrixLinearNs2454.1 Q h_step_hyp_20778 h_log_le_hyp_132).some h_step_hyp_43200 (PolynomialRingsNs136.1 Q h_step_hyp_20778 h_log_le_hyp_132).some h_step_hyp_6676
    (MatrixLinearNs1934.1 Q h_step_hyp_20778 h_log_le_hyp_132).some h_step_hyp_916 h_step_hyp_40630 h_step_hyp_2022 hζ
  exact h_step_hyp_47996 Z IsConvexMeasureExistsPred82

theorem convex_measure_prop_of_zmod_lem_290 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p} {h_step_hyp_53990 : ZmodLogZmodStruct w sc q' ((1 - lam) • g')} {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)}
    {ζ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g)}
    (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660) (h_step_hyp_9892 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_53990) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, ConvexMeasureConeNs2 Z v → v.integrable_integral_eq_of_tendsto_lem = 0 →
      tensorLiouvilleDef_126 (h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z)) v ≤ tensorLiouvilleDef_126 (ζ.Y Z) v + ConvexMeasureNs1482.tendstoDef sc 2 * norm_integral_eq_of_measurable_lem v := by
  classical
  intro v core_arithmetic_eq_lem_15176 h_step_hyp_28340
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_eq_hyp_4346
  have hI : Indep X' Z := (((convex_measure_iff_lem_102).1 h_eq_hyp_4346).2.2).symm
  set A := h_step_hyp_56660.Y Z with h_step_hyp_60346
  set B := lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' with h_step_hyp_21066
  set C := h_step_hyp_53990.Y X' with h_step_hyp_33144
  set D := h_step_hyp_46960.Y Z with h_step_hyp_8568
  have K := core_arithmetic_mem_lem_642 w.A X'
  have artinGaloisDef_92 : B ∈ absDef_476 w.A X' := ⟨ConvexMeasureNs1908.convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 hX'.1) lam, ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 lam X' hX'⟩
  have mvpoly_poly_coeff_le_lem_92 : C ∈ absDef_476 w.A X' := ⟨h_step_hyp_53990.fix X' hX', h_step_hyp_53990.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ absDef_476 w.A X' := K.box _ artinGaloisDef_92 _ mvpoly_poly_coeff_le_lem_92
  have coreArithmeticDef_1330 : ConvexMeasureConeNs2 Z A := h_step_hyp_56660.fix Z IsConvexMeasureExistsPred82
  have mvpolyPolyDerivDef_68 : ConvexMeasureConeNs2 Z D := h_step_hyp_46960.fix Z IsConvexMeasureExistsPred82
  have IsCoreArithmeticEqPred1338 : ConvexMeasureConeNs2 Z (A ⊞₂ D) := ConvexMeasureNs1908.convex_measure_eq_lem_178 coreArithmeticDef_1330 mvpolyPolyDerivDef_68
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := convex_measure_eq_of_zmod_lem_278 hX' hI artinGaloisDef_92 mvpoly_poly_coeff_le_lem_92 coreArithmeticDef_1330 mvpolyPolyDerivDef_68
  have mvpoly_poly_tot_deg_le_lem_206 : tensorLiouvilleDef_126 (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = tensorLiouvilleDef_126 (A ⊞₂ D) v := by
    rw [hT]
    have h := convex_measure_eq_of_zmod_lem_656 hX' hI cN K.zero IsCoreArithmeticEqPred1338 core_arithmetic_eq_lem_15176
    have h0 : tensorLiouvilleDef_126 (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
    rw [convex_measure_eq_lem_5090 (0 : w.A.M.F) v, convex_measure_eq_lem_2852, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ ConvexMeasureNs1482.tendstoDef sc 2 := convex_measure_le_of_zmod_lem_64 H h_step_hyp_40630 h_step_hyp_2022 hζ IsConvexMeasureExistsPred82
  have hlip := CoreArithmeticNs3666.convex_measure_le_lem_66 v (A ⊞₂ D) (ζ.Y Z)
  have hn := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [mvpoly_poly_tot_deg_le_lem_206, CoreArithmeticNs3666.convex_measure_eq_lem_500 (A ⊞₂ D) v, CoreArithmeticNs3666.convex_measure_eq_lem_500 (ζ.Y Z) v]
  linarith [mul_comm (norm_integral_eq_of_measurable_lem v) (ConvexMeasureNs1482.tendstoDef sc 2)]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
