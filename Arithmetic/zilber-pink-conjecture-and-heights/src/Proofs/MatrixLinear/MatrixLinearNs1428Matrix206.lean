import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixLe254
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

def matrixDef_206 (R : Type) [Field R] : MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [matrixLinearDef_962, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem core_arithmetic_eq_lem_25068 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x y = matrixDef_206 R x y := rfl
theorem matrix_linear_eq_zero_lem_84 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x y = -matrixLinearDef_962 y x := (neg_sub _ _).symm
theorem core_arithmetic_eq_of_det_lem_22 {R : Type} [Field R] (γ : IsMultiplicativeSpectrumPoint g) (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 (complexAnalyticDef_30 R γ * x) (complexAnalyticDef_30 R γ * y) = matrixLinearDef_962 x y := by
  unfold matrixLinearDef_962
  conv_rhs => rw [← core_arithmetic_eq_lem_11582 R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem matrix_eq_lem_2512 (x y : MatrixLinearNs2262 g r ℚ) : submoduleMatrixMatrixDef_2 (matrixLinearDef_962 x y) = matrixLinearDef_962 (submoduleMatrixMatrixDef_2 x) (submoduleMatrixMatrixDef_2 y) := by
  have matrix_eq_zero_lem_168 : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : MatrixLinearNs2262 g r ℚ, submoduleMatrixMatrixDef_2 (xᵀ * Matrix.J (Fin g) ℚ * y) = (submoduleMatrixMatrixDef_2 x)ᵀ * Matrix.J (Fin g) ℝ * submoduleMatrixMatrixDef_2 y := fun x y => by
    rw [← matrix_eq_zero_lem_168]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * submoduleMatrixMatrixDef_2 y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [matrixLinearDef_962, matrix_eq_lem_1226, h, h, matrixLinearDef_962]
def matrixDef_30 (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := submoduleMatrixMatrixDef_2
  map_add' := matrix_eq_lem_938
  map_smul' := fun c x => by rw [polynomial_rings_eq_of_matrix_lem_24, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* IsMultiplicativeSpectrumPoint g}
theorem mvpoly_poly_coeff_eq_lem_64 (π : Γ →* IsMultiplicativeSpectrumPoint g) (ν : AbelianHeightsNs14 g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (complexAnalyticDef_30 ℚ (π γ))) ∈ mvpoly_poly_tot_deg_exists_lem π := by
  have h : (fun γ => ν (complexAnalyticDef_30 ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (complexAnalyticDef_30 ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g))) _

theorem matrix_linear_eq_zero_of_submodule_lem_44 {b : Γ → MatrixLinearNs2262 g r ℚ} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} (hd : IsSubmoduleSubmoduleEqZeroPred2 π b B) (θ : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ)
    (θ' : AbelianHeightsNs14 g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (submoduleMatrixMatrixDef_2 (b γ)) = c - θ' (complexAnalyticDef_30 ℝ (π γ))) : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, θ x = 0 :=
  matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (submoduleMatrixMatrixDef_2 x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ matrixDef_30 _ _) ?_ x hx
    convert (mvpoly_poly_tot_deg_exists_lem π).sub_mem ((mvpoly_poly_tot_deg_exists_lem π).algebraMap_mem (l c)) (mvpoly_poly_coeff_eq_lem_64 π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ matrixDef_30 _ _)) using 1
    funext γ
    have : submoduleMatrixMatrixDef_2 (complexAnalyticDef_30 ℚ (π γ)) = complexAnalyticDef_30 ℝ (π γ) := by
      ext i j
      simp [submoduleMatrixMatrixDef_2, complexAnalyticDef_30]
    show l (θ (submoduleMatrixMatrixDef_2 (b γ))) = l c - l (θ' (submoduleMatrixMatrixDef_2 _))
    rw [h, map_sub, this]

theorem matrix_linear_mem_of_submodule_lem_204 {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, complexAnalyticDef_30 ℝ (π γ) * x ∈ submoduleMatrixSubmoduleDef ℝ B :=
  matrix_linear_mem_of_submodule_matrix_lem_4 _ (mulLeftLinearMap _ ℝ (complexAnalyticDef_30 ℝ (π γ))) fun x hx => by
    have := submodule_matrix_mem_lem_38 (h γ x hx)
    rwa [matrix_eq_lem_1986] at this
end

theorem matrix_linear_eq_zero_of_deriv_lem_2 (u1 : PolynomialRingsNs994) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : derivDef_38 a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [derivDef_38, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (matrix_linear_eq_zero_of_matrix_lem_48 u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem diff_eq_of_deriv_lem {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem matrix_linear_eq_lem_5492 : IsMatrixLinearEqPred1382 := by
  intro u1 mvpolyPolyDef_950 _ _ complex_analytic_eq_lem_732 h_step_hyp_14338 mvpoly_poly_tot_deg_le_lem_236 matrix_linear_le_lem_1930 coeff_nat_deg_norm_ne_zero_lem G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨IsIntegralExistsPred, a1, a2⟩ := matrix_linear_eq_lem_12306 X
  have mvpoly_poly_submodule_exists_lem_6 := (matrix_linear_le_lem_1930 G d e h S Γ hc hconn g X.toConvexMeasureNs2114).1
  have hb := fun γ => submodule_matrix_mem_lem_38 (W.mem γ)
  have hby : ∀ γ x, matrixLinearDef_962 (complexAnalyticDef_30 ℝ (X.π γ) * x) y = matrixLinearDef_962 x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, core_arithmetic_eq_of_det_lem_22]
  have hinv : ∀ γ, ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, χ (complexAnalyticDef_30 ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (matrix_linear_eq_zero_of_submodule_lem_44 W.core_arithmetic_prop_of_abs_lem_28 (χ ∘ₗ mulLeftLinearMap _ ℝ (complexAnalyticDef_30 ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (matrix_linear_mem_of_submodule_lem_204 W.artin_galois_exists_of_submodule_lem γ _ (hb δ))
    have h5 := hby γ (submoduleMatrixMatrixDef_2 (X.b δ))
    rw [X.IsAbsPropPred42.deriv_eq_lem_116, X.IsAbsPropPred42.matrix_det_eq_zero_lem_2] at h1
    simp only [matrix_eq_lem_938, polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_2512, matrix_eq_lem_1986] at h1
    simp only [core_arithmetic_eq_lem_25068] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (complexAnalyticDef_30 ℝ (X.π γ) * submoduleMatrixMatrixDef_2 (X.b δ)) - χ (submoduleMatrixMatrixDef_2 (X.b δ)) = 0 - 0
    linarith
  let lv : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (matrixDef_206 ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (matrixLinearDef_962 x y) := fun _ => rfl
  have h_log_norm_hyp_2 : ∀ z ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ v, v - y ∈ submoduleMatrixSubmoduleDef ℝ B → l (matrixLinearDef_962 z v) = l (matrixLinearDef_962 z y) := fun z hz v core_arithmetic_eq_lem_15176 => by
    have := hl z hz _ core_arithmetic_eq_lem_15176
    rwa [core_arithmetic_eq_lem_25068, map_sub, map_sub, sub_eq_zero] at this
  let F : (WittSubspaceNs134 G d e → MatrixLinearNs1734 r ℝ) → (MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ) → WittSubspaceNs134 G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have polynomial_rings_le_lem_80 : ∀ s θ, IsAnalyticMatrixMatrixEqPred ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (matrix_linear_eq_of_matrix_lem_1420 l fun i j => hs i j p hp).fun_add (matrix_linear_eq_of_matrix_lem_1420 θ fun i j => IsIntegralExistsPred i j p hp)
  have h_step_hyp_57524 : ∀ s θ, IsAnalyticMatrixMatrixEqPred ℝ s S → ∀ {β : ℂ → WittSubspaceNs134 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (polynomial_rings_le_lem_80 s θ hs _ hu) hβ.restrictScalars
  have polynomial_rings_eq_lem_3844 : ∀ s θ, IsAnalyticMatrixMatrixEqPred ℝ s S → ∀ {β : ℂ → WittSubspaceNs134 G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (convexMeasureDef_96 ℝ (fun t => s (β t)) u w) + θ (convexMeasureDef_96 ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => matrix_linear_eq_of_matrix_lem_166 hs hβ hu i j u rfl
    have h2 := fun i j => matrix_linear_eq_of_matrix_lem_166 IsIntegralExistsPred hβ hu i j u rfl
    rw [← deriv_eq_of_diff_matrix_lem l fun i j => (h1 i j).differentiableAt, ← deriv_eq_of_diff_matrix_lem θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (matrix_linear_eq_of_matrix_lem_1420 l h1).differentiableAt (matrix_linear_eq_of_matrix_lem_1420 θ h2).differentiableAt)
  have cr : ∀ θ θ' : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ submoduleMatrixSubmoduleDef ℝ B, lv z - θ' (IsAbsExistsPred380 (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → WittSubspaceNs134 G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := matrix_linear_mem_of_diff_submodule_lem _ (fun i j => (matrix_linear_eq_of_matrix_lem_166 IsIntegralExistsPred hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [polynomial_rings_eq_lem_3844 _ _ a1 hβ hu, polynomial_rings_eq_lem_3844 _ _ a2 hβ hu, (matrix_linear_eq_lem_1676 X hβ hu w).1, (matrix_linear_eq_lem_1676 X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, matrix_linear_eq_zero_lem_84 (X.v _), map_neg, h_log_norm_hyp_2 _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have matrix_eq_zero_lem_168 : ∀ p ∈ S, IsAbsExistsPred380 (X.pr p.2.1) * IsAbsExistsPred380 (X.pr p.2.1) = -1 := fun p hp => (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (PolynomialRingsNs216 (X.pr p.2.1)).PosDef := fun p hp => (mvpolyPolyDef_950 g _ (X.matrix_linear_eq_lem_6810 p hp).2).2.1.2.2
  let h_step_hyp_22620 : MatrixLinearNs2262 g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (IsAbsExistsPred380 (X.pr p0.2.1))
  have h_mem_hyp_3432 : ∀ p ∈ S, ∀ z ∈ submoduleMatrixSubmoduleDef ℝ B, h_step_hyp_22620 (IsAbsExistsPred380 (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := matrix_linear_eq_zero_lem_464 (mvpoly_poly_submodule_exists_lem_6 p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (IsAbsExistsPred380 (X.pr p.2.1)), matrix_eq_zero_lem_168 p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have h_card_eq_hyp_74 := @cr (lv - χ) (-h_step_hyp_22620) fun p hp z hz => by
    rw [LinearMap.neg_apply, h_mem_hyp_3432 p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := complex_analytic_eq_lem_732 G d e h S Γ hc hconn.isPreconnected _ (polynomial_rings_le_lem_80 _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := matrix_linear_mem_of_submodule_lem_204 W.artin_galois_exists_of_submodule_lem ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (complexAnalyticDef_36 γ p.2.1)) + (lv - χ) (X.v (complexAnalyticDef_36 γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, h_log_norm_hyp_2 _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (matrix_linear_eq_zero_of_deriv_lem_2 u1 (h_step_hyp_57524 _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => h_card_eq_hyp_74 hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.submodule_mem_lem_284 β hβ
      obtain ⟨C', hC'⟩ := coeff_nat_deg_norm_ne_zero_lem G g r d e h S Γ hc hconn X B W.artin_galois_exists_of_submodule_lem χ hinv
      have o : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const continuous_im
      have l1 := h_step_hyp_14338 (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (diff_eq_of_deriv_lem (h_step_hyp_57524 _ _ a1 (hβ.matrix_linear_eq_lem_6810 u hu) (hβ.mem u hu)).differentiableAt
          (h_step_hyp_57524 _ _ a2 (hβ.matrix_linear_eq_lem_6810 u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.matrix_linear_eq_lem_6810 u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, sum_eq_of_matrix_lem_176 l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have sqrtNormIntegralDef : IsAbsExistsPred294 fun u => -χ (X.v (β u).2.1) := abs_eq_lem_1260
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (matrix_linear_eq_zero_of_matrix_lem_80 (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (matrix_linear_eq_zero_of_matrix_lem_80 (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (matrix_linear_eq_zero_of_matrix_lem_80 (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := complex_analytic_le_lem_62 hu
          rw [matrix_linear_eq_lem_10622 (mvpoly_poly_submodule_exists_lem_6 p0 hp0 _ hm) W.inv]
          rw [← matrix_le_lem_254] at h3 h4
          have core_arithmetic_eq_lem_23628 : mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * mvpolyPolyDef_1412 (PolynomialRingsNs216 (X.pr (β u).2.1)) y y) * ackermannBound u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [matrix_le_lem_254, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') core_arithmetic_eq_lem_23628 h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨MatrixLinearNs1718, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨WittSubspaceNs1126, h2⟩ := sqrtNormIntegralDef (ε / 2) (half_pos hε)
      refine ⟨max MatrixLinearNs1718 WittSubspaceNs1126, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := mvpoly_poly_tot_deg_le_lem_236 G d e h S Γ hc hconn.isPreconnected _ (polynomial_rings_le_lem_80 _ (-h_step_hyp_22620) a2) fun β hβ hS => by
    have h1 := h_card_eq_hyp_74 hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := matrix_linear_eq_zero_of_submodule_lem_44 W.core_arithmetic_prop_of_abs_lem_28 h_step_hyp_22620 (h_step_hyp_22620 ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (h_step_hyp_22620 (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (complexAnalyticDef_36 γ.1 p0.2.1)) + -h_step_hyp_22620 (X.v (complexAnalyticDef_36 γ.1 p0.2.1)) = l _ + -h_step_hyp_22620 _ :=
      hψ _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - h_step_hyp_22620 (complexAnalyticDef_30 ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((h_mem_hyp_3432 p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (submoduleMatrixSubmoduleDef ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end OptimalSubvarieties.MatrixLinearNs1428
