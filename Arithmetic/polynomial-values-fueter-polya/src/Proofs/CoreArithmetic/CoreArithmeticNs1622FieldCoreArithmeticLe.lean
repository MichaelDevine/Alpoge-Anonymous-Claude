module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1622

theorem core_arithmetic_le_lem_1026 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h ≤ k * r) (hz : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z = r) (tensorLiouvilleDef_126 : k * r ^ 2 - e ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h z) (sum_ne_zero_of_abs_lem : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 z
  constructor
  · have IsSumZmodLePred8 := CoreArithmeticNs3666.convex_measure_le_lem_66 z h u
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 z h, CoreArithmeticNs3666.convex_measure_eq_lem_500 z u, hz, dist_comm] at IsSumZmodLePred8
    linarith [mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right sum_ne_zero_of_abs_lem pos.le
    · have norm : (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_1146, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev coreArithmeticDef_22 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem core_arithmetic_eq_lem_25704 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = matrixMatrixDef_262 K (coreArithmeticDef_22 N)) (s₁ s₂ : ℤ) : D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrixMatrixDef_262, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n k : ℕ}

theorem inj_zmod_eq_lem_12 (hn : 0 < n) (x : ℤ) : zmodZmodDef_120 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zmodZmodDef_120, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem inj_zmod_eq_lem : Function.Injective (zmodZmodDef_250 (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem core_arithmetic_eq_of_zmod_lem_60 {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodZmodStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω) (a) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E' a) := by
  rw [← sq_eq_sq₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _), ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, h.gram E a a hE,
    h.gram E' a a h_exp_le_hyp_114]

omit [NeZero p] in
theorem zmod_eq_of_inj_lem_18 (D : ConvexMeasureNs2026.Data2 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = matrixMatrixDef_262 _ (coreArithmeticDef_22 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.MatrixLinearNs2764 (s₁, s₂)) :
    D.convex_measure_eq_lem_120 (s₁, s₂) = primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) D.z (zmodZmodDef_250 ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (zmodZmodDef_250 ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, zmodZmodDef_250, mul_div_cancel₀ _ h₂']
  have polynomial_rings_eq_lem_4394 : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • ConvexMeasureNs2026.matrixDef_26 (zmodZmodDef_250 (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, ConvexMeasureNs2026.matrixDef_26, zmodZmodDef_250, matrixMatrixDef_262]⟩
  have scalar := ConvexMeasureNs2026.sum_eq_lem_1406 D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (zmodZmodDef_250 ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [convex_measure_eq_of_inj_lem_26 W.mass p (N := fun v => zmodZmodDef_250 (N v : ZMod p)) (inj_zmod_eq_lem.comp hN) fun v => ⟨_, D.int v⟩,
    convex_measure_eq_lem_2928 W.mass D _ polynomial_rings_eq_lem_4394 (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2, zmodZmodDef_250]), ← D.convex_measure_ne_zero_lem_170 off, point, scalar]
  simp
end Field

theorem core_arithmetic_prop_of_prime_inj_lem {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {N : Fin k → ℤ} (hg : ∀ v, E.submoduleZmodDef_2 v = coreArithmeticDef_22 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (polyDef_88 : ∀ E', E.ArtinGaloisNs1788 P E' → E'.MatrixLinearNs2764 (s₁, s₂) → dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef (s₁, s₂)))) (E'.convex_measure_eq_lem_120 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.primeDef_126 P (E.convex_measure_eq_lem_120 (primeDef (s₁, s₂)))) (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (fun v => zmodZmodDef_250 (N v : ZMod P))
      (fun v => A.primeDef_126 P (E.z v)) (zmodZmodDef_250 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : PrimeZmodPrimeStruct P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P _).1 e))
  obtain ⟨E', red⟩ := E.convex_measure_exists_of_prime_lem_4 P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have polynomial_rings_eq_lem_4394 : ∀ v, E'.g v = matrixMatrixDef_262 _ (coreArithmeticDef_22 (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.MatrixLinearNs2764 (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (core_arithmetic_eq_lem_25704 E' (polynomial_rings_eq_lem_4394 v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← zmod_eq_of_inj_lem_18 (W := A.res P) E' polynomial_rings_eq_lem_4394 hN h₂ off]
  exact polyDef_88 E' red off

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
