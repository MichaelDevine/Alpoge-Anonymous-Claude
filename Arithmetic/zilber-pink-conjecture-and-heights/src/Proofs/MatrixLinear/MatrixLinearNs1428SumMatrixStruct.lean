import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixEq1058
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem SumMatrixStruct (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • submoduleMatrixMatrixDef_2 (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, submoduleMatrixMatrixDef_2, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem matrix_exists_lem_94 {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem matrix_eq_lem_1804 {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem matrix_eq_lem_1640 (μ x : Matrix m n ℚ) : ((submoduleMatrixMatrixDef_2 μ)ᵀ * submoduleMatrixMatrixDef_2 x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, submoduleMatrixMatrixDef_2, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem matrix_exists_lem_272 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (submoduleMatrixMatrixDef_2 A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := matrix_eq_lem_1058 l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def IsMatrixMatrixEqPred4 {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem matrix_linear_eq_of_matrix_lem_1044 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : IsAnalyticMatrixMatrixEqPred ℝ f {u}) (h' : IsAnalyticMatrixMatrixEqPred ℝ f' {u}) :
    IsAnalyticMatrixMatrixEqPred ℝ (fun z => f z - f' z) {u} ∧ ∀ w, convexMeasureDef_96 ℝ (fun z => f z - f' z) u w = convexMeasureDef_96 ℝ f u w - convexMeasureDef_96 ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [convexMeasureDef_96, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem submodule_matrix_mem_lem_26 : SubmoduleMatrixStruct := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ submoduleMatrixSubmoduleDef ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := SumMatrixStruct x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (submodule_matrix_mem_lem_38 (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (matrixDef_30 m n), le_antisymm
    (matrix_linear_mem_of_submodule_matrix_lem_4 N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => matrix_linear_mem_of_submodule_lem_138 N (submoduleMatrixMatrixDef_2 (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((matrix_eq_lem_1058 l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := matrix_eq_lem_1804 φ
    obtain ⟨ι, s, b, l', e⟩ := SumMatrixStruct μ
    rw [hμ, matrix_exists_lem_94, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, matrix_linear_eq_of_matrix_lem_412, matrix_exists_lem_94, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem matrix_linear_eq_zero_lem_1264 : IsMatrixLinearEqPred188 := by
  intro mvpolyPolyDef_950 linear_recurrence_eq_lem_320 G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : MatrixLinearNs2262 g r R), matrixDef_206 R u u = 0 := fun u => sub_self _
  have core_arithmetic_eq_lem_15176 := fun p hp => matrix_linear_eq_of_matrix_lem_1044 (f' := fun _ => submoduleMatrixMatrixDef_2 v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => matrix_linear_mem_of_matrix_lem_64 ((2 : ℝ)⁻¹ • matrixDef_206 ℝ (submoduleMatrixMatrixDef_2 v₀)) (X.ran p hp).1
  have hs := fun p hp => matrix_linear_eq_of_matrix_lem_1044 (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toConvexMeasureNs2114, fun x => X.v x - submoduleMatrixMatrixDef_2 v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (X.v x), X.s₂,
    fun γ => X.b γ + complexAnalyticDef_30 ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • matrixLinearDef_962 (X.b γ) (complexAnalyticDef_30 ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • matrixLinearDef_962 v₀ (X.b γ + complexAnalyticDef_30 ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(core_arithmetic_eq_lem_15176 p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (matrix_card_abs_le_lem_8 _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.IsAbsPropPred42.IsMatrixSumEqPred2 γ).add (IsSymm.smul (matrix_card_abs_le_lem_8 _ _) _)).sub (IsSymm.smul (matrix_card_abs_le_lem_8 _ _) _)
  · simp only [X.IsAbsPropPred42.deriv_eq_lem_116, map_mul, matrix_eq_lem_2140, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← core_arithmetic_eq_of_det_lem_22 (X.π γ) (X.b δ), ← core_arithmetic_eq_of_det_lem_22 (X.π γ) v₀ (X.b δ + _)]
    simp only [X.IsAbsPropPred42.deriv_eq_lem_116, X.IsAbsPropPred42.matrix_det_eq_zero_lem_2, map_mul, matrix_eq_lem_2140, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, core_arithmetic_eq_lem_25068,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, matrix_eq_lem_1226, matrix_eq_lem_938, matrix_eq_lem_1986, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← core_arithmetic_eq_of_det_lem_22 (X.π γ) (submoduleMatrixMatrixDef_2 v₀) (X.v p.2.1)]
      simp only [matrix_eq_lem_1226, matrix_eq_lem_938, polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_2512, matrix_eq_lem_1986, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, core_arithmetic_eq_lem_25068, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, convexMeasureDef_96 ℝ (fun x => X.v x - submoduleMatrixMatrixDef_2 v₀) p.2.1 w = convexMeasureDef_96 ℝ X.v p.2.1 w := fun w => by
      rw [(core_arithmetic_eq_lem_15176 p hp).2]
      ext i j
      simp [convexMeasureDef_96]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show convexMeasureDef_96 ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [core_arithmetic_eq_lem_25068, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.submodule_mem_lem_284 β hβ
    obtain ⟨C', hC'⟩ := linear_recurrence_eq_lem_320 g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (matrix_linear_eq_lem_3262 X.toConvexMeasureNs2114 (hβ.mem u hu)) (hβ.matrix_linear_eq_lem_6810 u hu))
      fun u hu => (X.matrix_linear_eq_lem_6810 _ (hβ.mem u hu)).2
    let l : AbelianHeightsNs14 g ℝ →ₗ[ℝ] ℝ := IsMatrixMatrixEqPred4 (submoduleMatrixMatrixDef_2 v₀) ∘ₗ mulRightLinearMap _ ℝ (submoduleMatrixMatrixDef_2 v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (complex_analytic_le_lem_62 hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((submoduleMatrixMatrixDef_2 v₀)ᵀ * (PolynomialRingsNs216 (X.pr (β u).2.1) * submoduleMatrixMatrixDef_2 v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * ackermannBound u := by
      refine (sum_eq_of_matrix_lem_176 l (IsAbsExistsPred380 (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (matrix_linear_eq_zero_of_matrix_lem_80 (M := PolynomialRingsNs216 (X.pr (β u).2.1)) (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + submoduleMatrixMatrixDef_2 v₀)).1
    have h3 := (hC u hu).1
    simp only [matrix_le_lem_254, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem matrix_linear_eq_lem_9418 : IsMatrixLinearEqPred774 := by
  intro co mean coreArithmeticDef_2782 schemesCurvesDef_50 sum_eq_zero_of_matrix_lem_4 G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ := fun γ => IsMatrixMatrixEqPred4 μ ∘ₗ mulLeftLinearMap _ ℚ (complexAnalyticDef_30 ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, IsMatrixMatrixEqPred4 μ (complexAnalyticDef_30 ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := coreArithmeticDef_2782 g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toConvexMeasureNs2114) X.IsAbsPropPred42.deriv_eq_lem_116
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((mvpoly_poly_tot_deg_exists_lem X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((mvpoly_poly_tot_deg_exists_lem X.π).algebraMap_mem (IsMatrixMatrixEqPred4 μ (X.b γ))))
          show IsMatrixMatrixEqPred4 μ _ = IsMatrixMatrixEqPred4 μ _ - IsMatrixMatrixEqPred4 μ _
          rw [mul_one, X.IsAbsPropPred42.deriv_eq_lem_116, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (mvpoly_poly_tot_deg_exists_lem X.π).zero_mem
        | add x y _ _ hx hy => exact (mvpoly_poly_tot_deg_exists_lem X.π).add_mem hx hy
        | smul c x _ hx => exact (mvpoly_poly_tot_deg_exists_lem X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, matrix_linear_le_lem_2088⟩ := schemesCurvesDef_50 G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := sum_eq_zero_of_matrix_lem_4 G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg ConvexMeasureNs2114.π t1, ← Matrix.mul_assoc, ← matrix_eq_lem_2140, ← map_mul]
      exact (hK _).1 hx _) fun γ => (matrix_linear_le_lem_2088 γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ (IsMatrixMatrixEqPred4 (submoduleMatrixMatrixDef_2 μ)) (fun x hx => (matrix_eq_lem_1640 μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, matrix_eq_lem_2302, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((mvpoly_poly_tot_deg_exists_lem X.π).sub_mem ((mvpoly_poly_tot_deg_exists_lem X.π).algebraMap_mem
      (l (IsMatrixMatrixEqPred4 μ (X.v p.2.1)))) (mvpoly_poly_coeff_eq_lem_64 X.π (l ∘ₗ (IsMatrixMatrixEqPred4 μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ matrixDef_30 _ _)))
    have h1 : IsMatrixMatrixEqPred4 μ (X.v (complexAnalyticDef_36 γ.1 p.2.1) - _) = 0 := hμ _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p hp) p hp
    have h2 : submoduleMatrixMatrixDef_2 (complexAnalyticDef_30 ℚ (X.π γ)) = complexAnalyticDef_30 ℝ (X.π γ) := by
      ext i j
      simp [submoduleMatrixMatrixDef_2, complexAnalyticDef_30]
    have h3 := (matrix_eq_lem_1640 _ _).symm.trans (matrix_linear_eq_of_matrix_lem_412 l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (IsMatrixMatrixEqPred4 μ _) = l _ - l (IsMatrixMatrixEqPred4 μ (submoduleMatrixMatrixDef_2 (complexAnalyticDef_30 ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem matrix_linear_eq_lem_12828 : IsMatrixLinearEqPred1934 := by
  intro mvpoly_poly_tot_deg_le_lem_236 matrix_linear_le_lem_1930 G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have polynomial_rings_not_lem_24 : ∀ A : AbelianHeightsNs14 g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have convexMeasureDef_106 := fun γ : Γ => polynomial_rings_not_lem_24 (complexAnalyticDef_30 ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (complexAnalyticDef_36 γ.1 p.2.1) - X.v (complexAnalyticDef_36 γ.1 q.2.1) ∈ N := n1 _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p hp) _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have IsIntegralExistsPred := (matrix_linear_eq_lem_12306 X).1
  refine fun x hx => ⟨fun γ => convexMeasureDef_106 γ x hx, fun p0 hp0 => polynomial_rings_not_lem_24 _ (fun p hp q hq => matrix_linear_mem_of_submodule_lem_138 N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine mvpoly_poly_tot_deg_le_lem_236 G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (IsAbsExistsPred380 (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => matrix_linear_eq_of_matrix_lem_1420 _ fun i j => IsIntegralExistsPred i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (matrix_linear_eq_of_matrix_lem_166 IsIntegralExistsPred hβ hu i j 0 rfl).differentiableAt
  have hz := matrix_linear_mem_of_diff_submodule_lem N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := matrix_linear_eq_zero_lem_464 ((matrix_linear_le_lem_1930 G d e h S Γ hc hconn g X.toConvexMeasureNs2114).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (convexMeasureDef_106 γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(matrix_linear_eq_lem_1676 X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (deriv_eq_of_diff_matrix_lem _ hd 1).trans h1

theorem matrix_linear_eq_lem_4120 : IsMatrixLinearEqPred1568 := by
  intro mean coreArithmeticDef_224 coreArithmeticDef_2782 schemesCurvesDef_50 sum_eq_zero_of_matrix_lem_4 d0 h_step_hyp_12800 G g r d e _ _ h S Γ hc hconn X
  have hj := h_step_hyp_12800 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : MatrixLinearNs2262 g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (IsMatrixMatrixEqPred4 μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (coreArithmeticDef_224 _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := matrix_exists_lem_272 (m := artinGaloisDef_1040 g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((coreArithmeticDef_224 _ _).1 B _).1 (hB.ge ((hj _ (hB.le (submodule_matrix_mem_lem_38 hx))).1 γ)) convexMeasureDef_642
    rwa [← matrix_eq_lem_1986, h_ne_zero_hyp_608] at this
  obtain ⟨v₀, h0⟩ := coreArithmeticDef_2782 g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toConvexMeasureNs2114) X.IsAbsPropPred42.deriv_eq_lem_116 fun ν hν => by
    obtain ⟨μ, hμ⟩ := matrix_eq_lem_1804 ν
    have := d2 (submoduleMatrixMatrixDef_2 μ) ((n1 _).1 (hB ▸ matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ (IsMatrixMatrixEqPred4 (submoduleMatrixMatrixDef_2 μ)) fun x hx =>
      (matrix_eq_lem_1640 μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) convexMeasureDef_642
    simpa only [h_ne_zero_hyp_608, hμ] using this
  obtain ⟨Y, t1, t2, matrix_linear_le_lem_2088⟩ := schemesCurvesDef_50 G g r d e h S Γ hc hconn X v₀
  have h_step_hyp_3768 : Y.π = X.π := congrArg ConvexMeasureNs2114.π t1
  have tensor_liouville_eq_lem : Y.pr = X.pr := congrArg ConvexMeasureNs2114.pr t1
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := sum_eq_zero_of_matrix_lem_4 G g r d e h S Γ hc hconn Y B (h_step_hyp_3768 ▸ hst) fun γ => (matrix_linear_le_lem_2088 γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, matrix_linear_le_lem_2088⟩, h_step_hyp_3768 ▸ hst, fun γ => (matrix_linear_le_lem_2088 γ).1 ▸ h0 γ, fun ν hν x hx => ?_, core_arithmetic_le_lem_1694,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := matrix_eq_lem_1804 ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ submodule_matrix_mem_lem_38 hx)
    rwa [matrix_eq_lem_1640, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact tensor_liouville_eq_lem ▸ (hj x hx).2 p hp

end OptimalSubvarieties.MatrixLinearNs1428
