import Mathlib
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.CoreArithmetic.LCoreArithmeticIffPart2
import Proofs.ComplexAnalytic.QDiffDetDeriv

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open Matrix MvPolynomial Filter Topology

section h_step_hyp_54824
variable {D : PolynomialRingsNs280}

theorem matrix_linear_eq_lem_10226 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with h_step_hyp_6264
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem deriv_eq_lem_878 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) :
    W.matrix_eq_lem_36 D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.matrix_eq_lem_36
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [matrix_linear_eq_lem_10226 ch hy hs]

theorem deriv_eq_of_diff_lem_26 {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem deriv_eq_of_diff_lem_98 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.matrix_eq_lem_36 D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [deriv_eq_lem_878 ch hy]; exact deriv_eq_of_diff_lem_26 hf w

theorem matrix_linear_eq_lem_12058 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {β : Fin (W.deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (hβ : W.ComplexAnalyticNs18 D β) :
    ∃ ω : Fin (W.deriv_eq_zero_lem D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem ch hc ce (β a)).choose, fun a => (ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem matrix_linear_mem_lem_2520 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (diff_det_deriv_eq_lem : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct) {β : Fin (W.deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
    (hβ : W.ComplexAnalyticNs18 D β) (a : Fin (W.deriv_eq_zero_lem D)) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (κ : ℂ) (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) :
    D.ComplexAnalyticNs154 (W.matrix_eq_lem_36 D (β a) f) ∧ ∀ y ∈ D.X, W.matrix_eq_lem_36 D (β a) (f * g) y = f y * W.matrix_eq_lem_36 D (β a) g y + g y * W.matrix_eq_lem_36 D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.matrix_eq_lem_36 D (β a) u y = κ * W.matrix_eq_lem_36 D (β a) f y + W.matrix_eq_lem_36 D (β a) g y := by
  obtain ⟨ω, hω⟩ := matrix_linear_eq_lem_12058 ch hc ce hβ
  have artinGaloisDef_1592 := (ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem f).1 hf
  have complex_analytic_eq_lem_432 := (ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem g).1 hg
  rw [← hω a]
  refine ⟨(ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.matrix_eq_lem_36 D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v core_arithmetic_eq_lem_15176 => by
      have hv' := ch.bij.1 v core_arithmetic_eq_lem_15176
      dsimp only
      rw [deriv_eq_of_diff_lem_98 ch hv'.1 (ω a) (by rw [hv'.2]; exact (artinGaloisDef_1592 v core_arithmetic_eq_lem_15176).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (artinGaloisDef_1592.fderiv v m))
  · have hfy := artinGaloisDef_1592 _ (ch.bij.2 y hy).1
    have hgy := complex_analytic_eq_lem_432 _ (ch.bij.2 y hy).1
    rw [deriv_eq_of_diff_lem_98 ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, deriv_eq_of_diff_lem_98 ch hy _ hgy.differentiableAt,
      deriv_eq_of_diff_lem_98 ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := artinGaloisDef_1592 _ (ch.bij.2 y hy).1
    have hgy := complex_analytic_eq_lem_432 _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v core_arithmetic_eq_lem_15176
      rw [hu (ch.bij.1 v core_arithmetic_eq_lem_15176).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [deriv_eq_of_diff_lem_98 ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, deriv_eq_of_diff_lem_98 ch hy _ hfy.differentiableAt,
      deriv_eq_of_diff_lem_98 ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem matrix_linear_eq_lem_2826 {ξ : IsPolynomialRingsEqPred490 D.n ℂ} (h : D.artinGaloisDef_152 D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n ξ = ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_2772 D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_2772 D.n ξ = -ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n ξ := by
  have e := ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 ξ
  set a := ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n ξ
  set b := ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_2772 D.n ξ
  have h1 : D.artinGaloisDef_152 D.y₀ *ᵥ ξ = mvpoly_poly_eq_lem_10 (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • mvpoly_poly_eq_lem_10 (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512]
  have h2 : -Complex.I • ξ = mvpoly_poly_eq_lem_10 b + Complex.I • mvpoly_poly_eq_lem_10 (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [mvpoly_poly_eq_lem_10, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n) h1
  have r2 := congrArg (ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_2772 D.n) h1
  rw [ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_11126, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_11126] at r1
  rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_576, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_576] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem matrix_linear_le_lem_2268 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := matrix_linear_eq_lem_2826 (ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_zero_lem_130 ch u)
    rw [hu, mulVec_zero] at h1
    have e := ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [mvpoly_poly_eq_lem_10]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := matrix_linear_eq_lem_2826 (ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_zero_lem_130 ch u)
    exact ⟨-ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_2772 D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem lin_indep_eq_lem_36 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {β : Fin (W.deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (hβ : W.ComplexAnalyticNs18 D β)
    {ω : Fin (W.deriv_eq_zero_lem D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.deriv_eq_zero_lem D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := matrix_linear_le_lem_2268 ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem matrix_det_eq_of_sum_lem_6 {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_eq_lem_17920 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_eq_lem_17920, hx]
    · simp only [ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_eq_lem_17920, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, ComplexAnalyticNs6.ComplexAnalyticNs104.det_sum_mem_of_matrix_lem_6, one_mul]
  ring

theorem matrix_linear_mem_lem_836 (γ : matrixLinearDef_768 D.n) : MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem matrix_linear_eq_lem_7150 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (γ : matrixLinearDef_768 D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v)) v := by
  have a : ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176 ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 ch.B.mulVecLin v)
  refine (((((ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ)).mul (((ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176.const 1).add a).add
    (a.cont_measurable_norm_eq_lem.smul (2 : ℂ)⁻¹))).mul (.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add (.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [PolynomialRingsNs280.detDef_26, ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 ch hx, PolynomialRingsNs280.e2]

theorem analytic_abs_mem_lem {J : ℂ} (matrix_eq_zero_lem_168 : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem deriv_eq_of_analytic_lem_4 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) {v : Fin ch.N → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (h_measurable_hyp_90 : ∀ u ∈ ch.Ω, G (ch.cd (arithmeticAction γ (ch.pt u))) = D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (arithmeticAction γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v u) =
      D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 g (ch.bij.1 v core_arithmetic_eq_lem_15176).1)).1
  have matrix_eq_zero_lem_168 := matrix_linear_eq_lem_7150 ch γ core_arithmetic_eq_lem_15176
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (arithmeticAction γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.artin_galois_prop_lem_1672 γ g v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt).unique
      (((matrix_eq_zero_lem_168.differentiableAt.hasFDerivAt.pow m).mul (hG v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun x hx => h_measurable_hyp_90 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem matrix_det_deriv_eq_lem_12 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {β : Fin (W.deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (hβ : W.ComplexAnalyticNs18 D β)
    {ω : Fin (W.deriv_eq_zero_lem D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.deriv_eq_zero_lem D)) (Fin (W.deriv_eq_zero_lem D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := lin_indep_eq_lem_36 ch hc ce hβ hω
  let h_eq_hyp_5046 : (Fin (W.deriv_eq_zero_lem D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective h_eq_hyp_5046 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.deriv_eq_zero_lem D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective h_eq_hyp_5046 ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v with hA
  have j := ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_lem_128 ch hc ce core_arithmetic_eq_lem_15176 g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let MatrixLinearNs2224 := LinearMap.equivOfDetNeZero _ hd
  have h_step_hyp_12108 : ∀ z, A z = MatrixLinearNs2224 z := fun z => rfl
  let ConvexMeasureGenNs : (Fin (W.deriv_eq_zero_lem D) → ℂ) →ₗ[ℂ] (Fin (W.deriv_eq_zero_lem D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (MatrixLinearNs2224.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.deriv_eq_zero_lem D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' ConvexMeasureGenNs, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (ConvexMeasureGenNs (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, h_step_hyp_12108]
    simp [ConvexMeasureGenNs, h0]
  · have h_step_hyp_9172 : ConvexMeasureGenNs = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (MatrixLinearNs2224.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.deriv_eq_zero_lem D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', h_step_hyp_9172, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem matrix_eq_lem_1626 (ch : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (fr : Lie.MvpolyPolyCoeffStruct60) (diff_det_deriv_eq_lem : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct)
    {β : Fin (W.deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} (hβ : W.ComplexAnalyticNs18 D β) (Γ : Subgroup (matrixLinearDef_768 D.n)) (hΓ : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (w k : ℕ)
    (s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (W.deriv_eq_zero_lem D + 1) → ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (i : Fin (W.deriv_eq_zero_lem D + 1))
    (hs : ∀ j, PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ w (s · j)) (hf : PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ (w * k) f) :
    PolynomialRingsNs606.IsLinearRecurrenceMemPred2 D Γ (w * (k + W.deriv_eq_zero_lem D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.matrix_eq_lem_36 D (β a) (s · j) y :
      Fin (W.deriv_eq_zero_lem D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.matrix_eq_lem_36 D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := matrix_linear_eq_lem_12058 ch hc ce hβ
  let G : Fin (W.deriv_eq_zero_lem D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.deriv_eq_zero_lem D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have h_step_hyp_31806 : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have h_mem_hyp_3442 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have h_mem_hyp_530 : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [h_step_hyp_31806]; exact (ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem _).1 hf.1.1
    · rw [h_mem_hyp_3442 r h]; exact (ComplexAnalyticNs6.MatrixLinearNs984.artin_galois_prop_lem_1672 ch diff_det_deriv_eq_lem (s · r)).1 (hs r).1.1
  have h_eq_hyp_8270 : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.matrix_eq_lem_36 D (β a) (s · j) y :
      Fin (W.deriv_eq_zero_lem D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.matrix_eq_lem_36 D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.deriv_eq_zero_lem D + 1)) (Fin (W.deriv_eq_zero_lem D + 1)) ℂ).det := by
    intro y hy
    have h_mem_hyp_4048 := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_step_hyp_31806, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, deriv_eq_of_diff_lem_98 ch hy _ (f := f) ((h_mem_hyp_530 r _ h_mem_hyp_4048).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun h_step_hyp_31806 u).symm)), h_step_hyp_31806]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_mem_hyp_3442 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, deriv_eq_of_diff_lem_98 ch hy _ (f := (s · r)) ((h_mem_hyp_530 r _ h_mem_hyp_4048).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (h_mem_hyp_3442 r h) u).symm)), h_mem_hyp_3442 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := ComplexAnalyticNs6.MatrixLinearNs984.computable_eq_lem_4 hc ce fr diff_det_deriv_eq_lem D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [h_step_hyp_31806]
        exact ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_mem_lem_1202 hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [h_mem_hyp_3442 r h]
        exact ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_mem_lem_1202 (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let h_zmod_eq_hyp_34 : Matrix (Fin (W.deriv_eq_zero_lem D + 1)) (Fin (W.deriv_eq_zero_lem D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine ComplexAnalyticNs6.ComplexAnalyticNs104.core_arithmetic_mem_lem_1202 ((h1 _).1 h_zmod_eq_hyp_34.det.2) fun y hy => ?_
    rw [h_eq_hyp_8270 y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) h_zmod_eq_hyp_34).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [h_zmod_eq_hyp_34, X, h]
    · simp [h_zmod_eq_hyp_34, X, h]
  · have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (hΓ hγ)
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v core_arithmetic_eq_lem_15176).1
    have m1 := ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 g hy'
    have h_lt_hyp_1466 : D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (ComplexAnalyticNs6.ComplexAnalyticNs104.matrix_linear_eq_lem_128 ch hc ce core_arithmetic_eq_lem_15176 g)
    obtain ⟨C, hC, h_eq_hyp_7304⟩ := matrix_det_deriv_eq_lem_12 ch hc ce hβ hω g core_arithmetic_eq_lem_15176
    have matrix_linear_exists_lem_288 : ∀ u ∈ ch.Ω, ch.pt (ch.cd (arithmeticAction γ (ch.pt u))) = arithmeticAction γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [h_eq_hyp_8270 _ m1, h_eq_hyp_8270 _ hy', (ch.bij.1 v core_arithmetic_eq_lem_15176).2, ← matrix_linear_mem_lem_836]
    rw [matrix_det_eq_of_sum_lem_6 (x := fun r => X r v) (x' := fun r => X r (ch.cd (arithmeticAction γ (ch.pt v))))
      (t := fun r => if r = i then D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) ^ (w * k) else D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (arithmeticAction γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.detDef_26 (MatrixLinearNs642.B.artinGaloisDef_1108 ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (arithmeticAction γ (ch.pt v))) v) ?_ ?_ hC, h_eq_hyp_7304, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, matrix_linear_exists_lem_288 v core_arithmetic_eq_lem_15176, hf.2 γ hγ _ hy', ← matrix_linear_mem_lem_836]; ring
      · simp only [X, G, if_neg h, matrix_linear_exists_lem_288 v core_arithmetic_eq_lem_15176, (hs r).2 γ hγ _ hy', ← matrix_linear_mem_lem_836]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := deriv_eq_of_analytic_lem_4 ch g core_arithmetic_eq_lem_15176 (h_mem_hyp_530 r) (w * k) (fun u hu => by
          rw [h_step_hyp_31806]; simp only [matrix_linear_exists_lem_288 u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← matrix_linear_mem_lem_836]) u
        simp only [if_pos]
        rw [e, analytic_abs_mem_lem h_lt_hyp_1466, h_step_hyp_31806]
        simp only [X, if_pos, h_step_hyp_31806, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := deriv_eq_of_analytic_lem_4 ch g core_arithmetic_eq_lem_15176 (h_mem_hyp_530 r) w (fun u hu => by
          rw [h_mem_hyp_3442 r h]; simp only [matrix_linear_exists_lem_288 u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← matrix_linear_mem_lem_836]) u
        simp only [if_neg h]
        rw [e, analytic_abs_mem_lem h_lt_hyp_1466]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end h_step_hyp_54824

theorem matrix_linear_eq_lem_5614 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (diff_det_deriv_eq_lem : OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct) (fr : Lie.MvpolyPolyCoeffStruct60) : IsPolynomialRingsLtPred112 := by
  intro D β hβ
  obtain ⟨ch⟩ := ComplexAnalyticNs6.ComplexAnalyticNs144.ex hc ce diff_det_deriv_eq_lem D
  exact ⟨fun a f g κ hf hg => matrix_linear_mem_lem_2520 ch hc ce diff_det_deriv_eq_lem hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => matrix_eq_lem_1626 ch hc ce fr diff_det_deriv_eq_lem hβ Γ hΓ w k s f i hs hf⟩

theorem matrix_linear_eq_lem_10838 : IsPolynomialRingsLtPred112 := matrix_linear_eq_lem_5614 PureShimura.L.matrix_linear_eq_lem_10916 PureShimura.L.submodule_eq_lem_448 OptimalSubvarieties.MatrixLinearNs1428.Q.diff_det_deriv_eq_lem PureShimura.L.core_arithmetic_eq_lem_10876

end PureShimura.CombinatoricsGraphNs948
