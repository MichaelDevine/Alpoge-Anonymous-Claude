module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1622

theorem core_arithmetic_le_lem_1026 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h ≤ k * r) (hz : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z = r) (tensorLiouvilleDef_126 : k * r ^ 2 - e ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h z) (sum_ne_zero_of_abs_lem : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have IsSumZmodLePred8 := CoreArithmeticNs3666.abs_le_lem_896 z h u
  rw [hz, CoreArithmeticNs3666.convex_measure_eq_lem_500 z h, CoreArithmeticNs3666.convex_measure_eq_lem_500 z u] at IsSumZmodLePred8
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 IsSumZmodLePred8).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have abs_le_lem_1542 := CoreArithmeticNs3666.convex_measure_le_lem_1476 (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at abs_le_lem_1542
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, abs_le_lem_1542, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h := mul_nonneg (by positivity) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 h)
    have a1 : 1 / (k : ℝ) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left tensorLiouvilleDef_126 (show (0 : ℝ) ≤ 1 / k by positivity)
    have polynomial_rings_le_lem_1128 : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev coreArithmeticDef_22 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem core_arithmetic_eq_lem_25704 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = matrixMatrixDef_262 K (coreArithmeticDef_22 N)) (s₁ s₂ : ℤ) : D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg]
  simp [matrixMatrixDef_262, coreArithmeticDef_22]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n k : ℕ}

theorem inj_zmod_eq_lem_12 (hn : 0 < n) (x : ℤ) : zmodZmodDef_120 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zmodZmodDef_120, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem inj_zmod_eq_lem : Function.Injective (zmodZmodDef_250 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem core_arithmetic_eq_of_zmod_lem_60 {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω) (a) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a h_exp_le_hyp_114
  rw [← h2] at h1
  simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, dist_self] at h1
  have n1 : 0 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) := dist_nonneg
  have polynomial_rings_not_lem_24 : 0 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E' a)),
    sq_nonneg (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E' a))]

omit [NeZero p] in
theorem zmod_eq_of_inj_lem_18 (D : ConvexMeasureNs2026.Data2 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = matrixMatrixDef_262 _ (coreArithmeticDef_22 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.MatrixLinearNs2764 (s₁, s₂)) :
    D.convex_measure_eq_lem_120 (s₁, s₂) = primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) D.z (zmodZmodDef_250 ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => zmodZmodDef_250 (p := p) (N v : ZMod p) := inj_zmod_eq_lem.comp hN
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 D off, primeDef_4, MatrixLinearNs370.convex_measure_eq_lem_7620 p _ _ _ D (fun v => zmodZmodDef_250 (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg]
    simp [matrixMatrixDef_262, coreArithmeticDef_22, zmodZmodDef_250, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := ConvexMeasureNs2026.sum_eq_lem_1406 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [FilteredRingGrading.convex_measure_eq_lem_2798]) (by simp) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (zmodZmodDef_250 ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, FilteredRingGrading.convex_measure_eq_lem_2798] at key
  rw [← key]
  congr 1
  simp only [zmodZmodDef_250, map_div₀, map_intCast]
  simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem core_arithmetic_prop_of_prime_inj_lem {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {N : Fin k → ℤ} (hg : ∀ v, E.submoduleZmodDef_2 v = coreArithmeticDef_22 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (polyDef_88 : ∀ E', E.ArtinGaloisNs1788 P E' → E'.MatrixLinearNs2764 (s₁, s₂) → dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef (s₁, s₂)))) (E'.convex_measure_eq_lem_120 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef (s₁, s₂)))) (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (fun v => zmodZmodDef_250 (N v : ZMod P))
      (fun v => A.primeDef_126 P (E.z v)) (zmodZmodDef_250 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have tensorPower : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [coreArithmeticDef_22] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', h_exp_le_hyp_114⟩ := E.convex_measure_exists_of_prime_lem_4 P tensorPower
  have h_step_hyp_12802 : ∀ v, E'.g v = matrixMatrixDef_262 _ (coreArithmeticDef_22 (N v)) := fun v => by rw [h_exp_le_hyp_114.1 v, hg]
  have off : E'.MatrixLinearNs2764 ((s₁ : PrimeZmodPrimeStruct P), (s₂ : PrimeZmodPrimeStruct P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (PrimeZmodPrimeStruct P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [core_arithmetic_eq_lem_25704 E' (h_step_hyp_12802 v)]
      rw [← map_intCast (algebraMap (ZMod P) (PrimeZmodPrimeStruct P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := polyDef_88 E' h_exp_le_hyp_114 off
  rwa [zmod_eq_of_inj_lem_18 (W := A.res P) E' h_step_hyp_12802 hN h₂ off, show E'.z = _ from funext h_exp_le_hyp_114.2.1] at key

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
