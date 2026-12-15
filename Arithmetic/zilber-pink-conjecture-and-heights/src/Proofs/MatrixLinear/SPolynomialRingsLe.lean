import Proofs.MatrixLinear.SDiffDeriv2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set Filter Topology
open OptimalSubvarieties (matrixMatrixDef_14)
variable {n m : ℕ} {D : SchemesCurvesNs262 n} {y y₀ : IsPolynomialRingsEqPred490 n ℝ} {ξ δ : IsPolynomialRingsEqPred490 n ℂ}

def IsPolynomialRingsLePred174 : Prop := ∀ n (D : SchemesCurvesNs262 n) y₀, ConvexMeasureNs26 D y₀ → ∃ (O : Set (IsPolynomialRingsEqPred490 n ℂ)) (Ψ : IsPolynomialRingsEqPred490 n ℂ → IsPolynomialRingsEqPred490 n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ SchemesCurvesNs116 D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ LinearRecurrenceNatNs8 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = mvpolyPolyMvpolyDef_246 D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem linear_recurrence_prop_lem_114 (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem matrix_eq_lem_2714 (c : ℂ) {f : E → IsPolynomialRingsEqPred490 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  linear_recurrence_prop_lem_114 ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem matrix_linear_eq_of_matrix_lem_658 (A : Matrix (Fin m) (Fin n) ℂ) {f : E → IsPolynomialRingsEqPred490 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  linear_recurrence_prop_lem_114 (A.mulVecLin.restrictScalars ℝ) h
theorem det_ne_zero_lem_86 {f g : E → IsPolynomialRingsEqPred490 n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (linear_recurrence_prop_lem_114 ((entryLinearMap ℂ ℂ i j ∘ₗ matrixDef_478 D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem matrix_linear_eq_of_matrix_det_lem_94 {k : E → CoreArithmeticNs1920 n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : CoreArithmeticNs1920 n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem matrix_linear_eq_lem_13856 {L : MatrixMatrixSumStruct n} {b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ matrixLinearDef_486 L y) : AnalyticAt ℝ (absDef_232 L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => linear_recurrence_prop_lem_114 (entryLinearMap ℝ ℝ p q ∘ₗ matrixDef_478 L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (matrix_linear_eq_of_matrix_det_lem_94 (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (det_iff_lem_14 h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : CoreArithmeticNs1920 n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem matrix_linear_eq_lem_2462 {L : MatrixMatrixSumStruct n} (e : ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ξ = -I • ξ) : MatrixLinearNs2128 L y (reLm ∘ ξ) ∧ Lie.IsMvpolyPolyMvpolyLePred2 L y (reLm ∘ ξ) = ξ := by
  rw [matrix_eq_lem_400] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (matrix_linear_mem_of_matrix_lem_36 reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (matrix_linear_mem_of_matrix_lem_36 imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨matrix_linear_iff_lem_1210.2 (by rw [a, b]), by rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, a, ← matrix_linear_iff_lem_1276]⟩
theorem matrix_eq_lem_1154 (α : Matrix (Fin m) (Fin n) ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : mvpolyPolyMvpolyDef_106 ℂ α *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) := by
  rw [← matrix_linear_eq_of_matrix_lem_516, ← matrix_eq_lem_1014 ofRealHom]; rfl
namespace MatrixLinearNs42
variable {L' : MatrixMatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : MatrixLinearNs42 D L' α β) (h : ConvexMeasureNs26 D y₀)
include A
theorem polynomial_rings_eq_lem_24 (y : IsPolynomialRingsEqPred490 n ℝ) : mvpolyPolyMvpolyDef_106 ℂ α *ᵥ m₀ D y = -I • mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.matrix_linear_iff_lem_906, matrix_eq_lem_1154, smul_zero, sub_zero]
theorem norm_le_of_matrix_abs_lem_2 (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ = -I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ x) e
  simpa [A.matrix_linear_eq_lem_2952, A.polynomial_rings_eq_lem_24, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_11984, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem matrix_linear_eq_zero_lem_166 (d0 : δ ∈ G D ℂ 0) (q : mvpolyPolyMvpolyDef_106 ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0 → mvpoly_poly_eq_lem_10 z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  schemes_curves_eq_zero_of_submodule_lem fun f => by
    have a : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← matrix_linear_mem_of_matrix_lem_36, show matrixMatrixDef_14 (mvpolyPolyMvpolyDef_106 ℝ α) = mvpolyPolyMvpolyDef_106 ℂ α from matrix_eq_lem_1014 ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0 → z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← matrix_linear_mem_of_matrix_lem_36, ← f.map_zero, ← p z u v, matrix_linear_mem_lem_940]
      simp [dotProduct, mvpoly_poly_eq_lem_10, matrixMatrixDef_14, ← real_smul]
    exact A.submoduleDef_248 h (matrix_linear_mem_lem_2412 f d0) a (b _ polynomial_rings_lt_lem_158 A.matrix_linear_iff_lem_906) (b _ (matrix_linear_mem_lem_2412 f d0) a)
theorem MatrixLinearNs2180 (hy : y ∈ LinearRecurrenceNatNs8 D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ) ∈ matrixLinearDef_486 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀))
    (q : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y = absDef_232 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) (reLm ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ))) : SchemesCurvesNs116 D (m₀ D y₀) ξ (m₀ D y) := by
  have a := submodule_eq_zero_lem_24 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 hy)
  have k := sub_mem a (add_mem (submodule_eq_zero_lem_24 h) x0)
  refine sub_eq_zero.1 (A.matrix_linear_eq_zero_lem_166 h (sub_mem (matrix_linear_mem_lem_996 a k) k) ?_ fun z z0 matrix_linear_mem_lem_1776 => ?_)
  · have := matrix_linear_eq_lem_302 (D := ⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩) (A.matrix_linear_nonempty_lem_12 h) b
    rw [← q, (matrix_linear_eq_lem_2462 (A.norm_le_of_matrix_abs_lem_2 e)).2, PolynomialRingsNs280.artinGaloisDef_152] at this
    rw [mulVec_sub, A.matrix_linear_eq_lem_2952, show mvpolyPolyMvpolyDef_106 ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y) - (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) + I • mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.polynomial_rings_eq_lem_24, A.polynomial_rings_eq_lem_24, smul_sub, smul_add, smul_smul]; simp, A.polynomial_rings_eq_lem_24, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, mvpoly_poly_eq_lem_10 z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_eq_lem_1910, (A.matrix_linear_iff_lem_946 (PolynomialRingsNs96 z0)).1 (by rw [matrix_eq_lem_1154, matrix_linear_mem_lem_1776, matrix_linear_eq_zero_lem_54]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • mvpoly_poly_eq_lem_10 (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show mvpoly_poly_eq_lem_10 (y - y₀) = mvpoly_poly_eq_lem_10 y - mvpoly_poly_eq_lem_10 y₀ from map_sub (matrixLinearDef_406 n) _ _]; module, mulVec_add, dotProduct_add, c _ (submodule_eq_zero_lem_24 h),
      mulVec_smul, dotProduct_smul, ← LT.A.matrix_inj_exists_lem_10, (A.abs_exists_lem_148 h hy).2 z z0 matrix_linear_mem_lem_1776]
    simp
theorem SchemesCurvesStruct118 : ∃ γ : IsPolynomialRingsEqPred490 m ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ, ∀ y ∈ LinearRecurrenceNatNs8 D y₀, y₀ + γ (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y - mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0 → z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((mvpolyPolyMvpolyDef_106 ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.submoduleDef_248 h d.2.1 q (d.2.2 _ polynomial_rings_lt_lem_158 A.matrix_linear_iff_lem_906) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (LinearRecurrenceNatNs8.convex_measure_le_lem_18 q).1 h.1, (A.abs_exists_lem_148 h q).2⟩)⟩
end MatrixLinearNs42
def lift (D : SchemesCurvesNs262 n) (y : IsPolynomialRingsEqPred490 n ℝ) (ξ : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ ξ)
  mvpolyPolyMvpolyDef_246 D y v (BinaryPolynomial D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ ξ)
theorem matrix_linear_eq_lem_5020 {f : IsPolynomialRingsEqPred490 n ℂ → IsPolynomialRingsEqPred490 n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (matrix_eq_lem_2714 _ (linear_recurrence_prop_lem_114 (matrixLinearDef_406 n) h)).fun_sub analyticAt_const
  have b := matrix_linear_eq_of_matrix_lem_658 (PolynomialRingsNs244 D ℂ) (analyticAt_id (z := ξ))
  have c := linear_recurrence_prop_lem_114 (matrixLinearDef_406 n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (det_ne_zero_lem_86 (D := D) a b)
  have d := (a.fun_add (det_ne_zero_lem_86 (D := D) c a)).fun_add (matrix_eq_lem_2714 2⁻¹ (det_ne_zero_lem_86 (D := D) c (det_ne_zero_lem_86 (D := D) c a)))
  simp only [lift, matrix_linear_mem_lem_868, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (det_ne_zero_lem_86 ((matrix_linear_eq_of_matrix_lem_658 _ analyticAt_id).fun_sub (matrix_eq_lem_2714 _ (det_ne_zero_lem_86 c b))) d)
theorem matrix_linear_prop_of_matrix_lem : IsPolynomialRingsLePred174 := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := matrix_linear_eventually_lem_2 D
  obtain ⟨γ, g⟩ := A.SchemesCurvesStruct118 h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : MatrixLinearNs2040 D y₀ χ := fun v q => (p v q).2
  have P := A.matrix_linear_nonempty_lem_12 h
  let b : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℝ] IsPolynomialRingsEqPred490 m ℝ := reLm.compLeft _ ∘ₗ (mvpolyPolyMvpolyDef_106 ℂ α).mulVecLin.restrictScalars ℝ
  have matrix_linear_eq_lem_4104 : ∀ ξ, reLm ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ CoreArithmeticNs20 D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.matrix_linear_eq_zero_lem_960]; rfl
  have k : ∀ ξ, b ξ ∈ matrixLinearDef_486 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) → ∃ y ∈ LinearRecurrenceNatNs8 D y₀, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y = absDef_232 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.convex_measure_eq_of_bij_lem h).surjOn ((closed_eq_lem_2 P).1.ge ⟨_, q, rfl⟩)
  have core_arithmetic_eq_lem_15176 : ∀ y ∈ LinearRecurrenceNatNs8 D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => matrix_linear_mem_lem_2412 ((-2 : ℝ) • reLm) (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 q)) (prod_eq_lem_6 ξ))
  have hs := fun y q ξ => sub_mem (log_sum_prod_exists_lem ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (matrix_linear_eq_zero_lem_256 (PolynomialRingsNs96 (core_arithmetic_eq_lem_15176 y q ξ)) (prod_eq_lem_6 ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' matrixLinearDef_486 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (absDef_232 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) (b ξ) - mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (convex_eq_lem_12.linear_preimage b), ⟨by simp, by simpa using (matrix_linear_mem_lem_954 P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, matrix_linear_eq_lem_5020 (analyticAt_const.fun_add
      (linear_recurrence_prop_lem_114 γ (((matrix_linear_eq_lem_13856 q.2).comp (linear_recurrence_prop_lem_114 b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (matrix_linear_mem_lem_954 P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : IsPolynomialRingsEqPred490 n ℂ) = 0 from funext fun _ => map_zero _, matrix_linear_mem_lem_238 h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (abs_mem_lem_354 (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (matrix_linear_eq_lem_2462 (A.norm_le_of_matrix_abs_lem_2 e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := CoreArithmeticNs3006 (submodule_eq_zero_lem_24 h) q.1
    have t := A.MatrixLinearNs2180 h a (matrix_abs_lt_lem_2 ξ) e0 (matrix_linear_eq_lem_4104 ξ ▸ q.2) (matrix_linear_eq_lem_4104 ξ ▸ e)
    have := MatrixLinearNs352 h (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) (matrix_abs_lt_lem_2 ξ) e0 t (core_arithmetic_eq_lem_15176 y a ξ) (hs y a ξ) (IsMatrixLinearEqZeroPred34 h (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) (matrix_abs_lt_lem_2 ξ) e0 t p ((A.abs_exists_lem_148 h a).1 χ p) (prod_eq_lem_6 ξ) e1)
    rw [sub_add_cancel, matrix_linear_exists_lem_22] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, core_arithmetic_eq_lem_15176 y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (closed_eq_lem_2 P).1.le (A.combinatorics_graph_exists_lem_4 h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ ξ) = u := by
    have z := matrix_linear_eq_lem_12942 (D := ⟨m, L', _, P⟩) u1.1
    have i := A.matrix_linear_iff_lem_572 (Lie.IsMvpolyPolyMvpolyLePred2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) u)
    refine ⟨coreArithmeticDef_2384 (ad D.L ℂ (m₀ D y₀)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ β *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, core_arithmetic_eq_lem_3972 (matrix_linear_eq_lem_10042 h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.IsMvpolyPolyMvpolyLePred2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) u)) (matrix_linear_mem_lem_1394 (D := ⟨m, L', _, P⟩) (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ y₀) u)⟩
    · rw [coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) i)) (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) i))
    · simp only [PolynomialRingsNs280.artinGaloisDef_152] at z
      simp only [coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.matrix_linear_eq_lem_2952, A.polynomial_rings_eq_lem_24, A.matrix_linear_mem_lem_1938, matrix_linear_eq_zero_lem_1314, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := PolynomialRingsNs120 h (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) x0 e (A.MatrixLinearNs2180 h a x0 e (f ▸ u1) (f ▸ core_arithmetic_eq_lem_20322.symm)) (PolynomialRingsNs96 c)
  have matrix_linear_lt_lem_352 := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (matrix_linear_eq_zero_lem_256 (PolynomialRingsNs96 c) t1))
  obtain ⟨p0, p1, p2⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 x0 t1 matrix_linear_lt_lem_352
  have matrix_linear_eq_lem_12402 := (matrix_linear_eq_lem_4104 _).symm.trans ((congrArg (fun x => reLm ∘ (mvpolyPolyMvpolyDef_106 ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) matrix_linear_eq_lem_12402).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, IsCoreArithmeticLePred4 h matrix_linear_lt_lem_352]; abel
  · simp only [matrix_linear_eq_lem_12402, core_arithmetic_eq_lem_20322, g y a, lift, p1, p2, matrix_linear_le_lem_2088, matrix_linear_mem_lem_336 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) c, add_sub_cancel_right]
end MixedShimura.S
