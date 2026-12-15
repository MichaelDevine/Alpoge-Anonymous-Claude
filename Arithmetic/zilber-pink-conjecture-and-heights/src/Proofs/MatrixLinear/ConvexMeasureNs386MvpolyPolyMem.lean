import Proofs.ComplexAnalytic.ConvexMeasureNs386ContMem20
import Proofs.PolynomialRings.MixedShimuraSchemesCurves666
import Proofs.ComplexAnalytic.PComplexAnalyticMvpoly
import Proofs.MatrixLinear.SMatrixLinearEqPart2
import Proofs.MatrixLinear.MixedShimuraAbsExists138

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura Filter Topology CoreArithmeticNs3622 MixedShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open OptimalSubvarieties (co matrixMatrixDef_14 matrixLinearDef_1370 absDef_574)
open OptimalSubvarieties.MatrixLinearNs1428 (absProdDef cardProdDef)
variable {n g r M : ℕ} {B : CoreArithmeticNs3622 g} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {𝔲 : OptimalSubvarieties.Sub r}

theorem mvpoly_poly_mem_of_deg_lem (a : CoreArithmeticStruct268) {𝒯} (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ T ∈ absDef_574 g r, ∀ k,
    co M (MatrixLinearNs2372.arithmeticAction β.1 T) k ^ (2 * E) = (MatrixLinearNs2372.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := coreArithmeticDef_2492.mono
  refine ⟨e * (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((coreArithmeticDef_2492.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem matrix_linear_mem_lem_1144 {γ : matrixLinearDef_768 n} (h : IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧
    (IsFrame D μ₀ (γ.1.map Int.cast *ᵥ μ) F → IsFrame D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : matrixMatrixDef_14 (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.matrix_linear_mem_lem_2376 h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (PureShimura.L.matrix_linear_eq_lem_8980 γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.matrix_linear_iff_lem_548.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem matrix_linear_eventually_of_cont_lem_6 {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : ArtinGaloisStruct624) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {e : CoreArithmeticNs40 D μ₀ r B 𝔲} {Λ : Subgroup (matrixLinearDef_768 n)} {k q : ℕ} {s : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, IsForm D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * schemesCurvesDef_666 σ (of F) ^ k)
include fx h₀ hf p
theorem matrix_linear_eq_lem_4426 {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => diff_deriv_eq_lem (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (diff_deriv_eq_lem (Φ w)) (L i j)
  have matrix_linear_eq_lem_6810 : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ IsFrame D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (matrix_linear_eventually_of_cont_lem_6 matrix_linear_eq_lem_6810.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (matrix_linear_eq_lem_6810.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ IsFrame D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => schemesCurvesDef_666 σ (of (F w))) v := OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => OptimalSubvarieties.MatrixLinearNs1428.P.mvpoly_poly_eq_lem_680 h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem matrix_linear_mem_of_exp_abs_lem (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (im : IsNormAbsSumExistsPred2) {z : ℂ → B.P r} (hz : ∀ u ∈ MatrixLinearNs4, z u ∈ e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
    (t1 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (OptimalSubvarieties.matrixLinearDef_1292 (z u).1, mvpoly_poly_eq_lem_10 (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(matrixLinearDef_1370 (z u).1 i j).im| : ℂ)) ∈ ex matrix_linear_le_lem_32) :
    (fun u => ψ (z u)) ∈ ex matrix_linear_le_lem_32 := by
  have m₀ : μ₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsFrame D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 polynomial_rings_not_lem_24 using hz
  choose! A t a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using fun u (m : u ∈ MatrixLinearNs4) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := artinGaloisDef_260 n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ MatrixLinearNs4, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex matrix_linear_le_lem_32 := fun c φ h => by
    refine combinatorics_graph_le_lem_722 (pow_mem ((ex matrix_linear_le_lem_32).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← polynomial_rings_not_lem_24 u m]
    exact ((mul_le_mul (le_abs_self c) (polynomial_rings_le_lem_1128 u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have core_arithmetic_le_lem_5742 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => I • mvpoly_poly_eq_lem_10 (t u) := .smul (.coreArithmeticDef_34 fun i => .convexMeasureDef_16 (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have core_arithmetic_le_lem_5916 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.matrix_linear_prop_of_mvpoly_poly_lem_16 l).core_arithmetic_prop_lem_12 core_arithmetic_le_lem_5742).IsSumPrimeExistsPred2 fun u m => by
    rw [← polynomial_rings_not_lem_24 u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace core_arithmetic_le_lem_5916 : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex matrix_linear_le_lem_32 := norm_iff_lem_24.2 fun i => core_arithmetic_le_lem_5916 (LinearMap.proj i)
  replace core_arithmetic_le_lem_5916 : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex matrix_linear_le_lem_32 := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex matrix_linear_le_lem_32).smul_mem (pow_mem (add_mem (one_mem _) core_arithmetic_le_lem_5916) N) (C' : ℂ)
  have core_arithmetic_le_lem_306 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => (A u)⁻¹.map ofReal := .matrixDef fun i j => polynomial_rings_iff_of_norm_lem core_arithmetic_le_lem_5916 fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have core_arithmetic_le_lem_2382 : ComplexAnalyticNs166 (ex matrix_linear_le_lem_32) fun u => ad D.L ℂ (-(I • mvpoly_poly_eq_lem_10 (t u))) := core_arithmetic_le_lem_5742.matrix_linear_prop_of_mvpoly_poly_lem_16 (PureShimura.L.matrixDef_478 D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', core_arithmetic_le_lem_2118⟩ : ∃ F' : ℂ → MatrixLinearNs718 D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • mvpoly_poly_eq_lem_10 (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex matrix_linear_le_lem_32 := ⟨_, fun _ => rfl, (((ComplexAnalyticNs166.const 1).add core_arithmetic_le_lem_2382).mvpoly_poly_eq_lem_4.mul (core_arithmetic_le_lem_306.mvpoly_poly_eq_lem_4.mul (.const (of F)))).artinGaloisDef_934⟩
  have core_arithmetic_le_lem_1870 : (fun u => schemesCurvesDef_666 σ (of (F' u))) ∈ ex matrix_linear_le_lem_32 := core_arithmetic_iff_lem_114 (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => core_arithmetic_le_lem_2118 x.1 x.2) σ
  have core_arithmetic_le_lem_5120 : ∀ χ, (fun u => OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ -(I • mvpoly_poly_eq_lem_10 (t u)))) ∈ ex matrix_linear_le_lem_32 := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖matrix_det_eq_lem_2 ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [mvpoly_poly_eq_lem_10] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have core_arithmetic_le_lem_310 : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex matrix_linear_le_lem_32 := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine combinatorics_graph_le_lem_722 ((ex matrix_linear_le_lem_32).smul_mem (core_arithmetic_le_lem_5120 χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.PolynomialRingsNs96 (a2 u m)))) _ _ (polynomial_rings_le_lem_1056 u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine combinatorics_graph_le_lem_722 (mul_mem (pow_mem (sum_mem core_arithmetic_le_lem_310) q) (pow_mem core_arithmetic_le_lem_1870 k)) fun u _ m => ?_
  rw [← polynomial_rings_not_lem_24 u m, p _ (F' u) (e' u ▸ (polynomial_rings_le_lem_1056 u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem schemes_curves_eq_lem_2 {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (ConvexMeasureNs1902 : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem val_exists_lem (a : CoreArithmeticStruct268) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {Γ Λ} (gp : e.IsComplexAnalyticIffPred M Γ) (le : Λ ≤ Γ)
    (lv : F.CanonicalHeights) {h_step_hyp_5426 h_step_hyp_7054} (coreArithmeticDef_2492 : OptimalSubvarieties.DetStruct g r M h_step_hyp_5426) (b : B.D.Base M θ h_step_hyp_7054) {k : ℕ} {s : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, IsForm D μ₀ Λ k χ (f χ)) (c₀ : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, IsFrame D μ₀ μ F → artin_galois_exists_lem_240 (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ), schemesCurvesDef_666 σ (F * u) = u.det ^ q * schemesCurvesDef_666 σ F) ∧ ∀ μ F, IsFrame D μ₀ μ F → schemesCurvesDef_666 σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * schemesCurvesDef_666 σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ → MatrixLinearNs556 M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ ComplexAnalyticNs6.ArtinGaloisNs2378 U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := deriv_norm_integral_le_lem_2 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := mvpoly_poly_mem_of_deg_lem a coreArithmeticDef_2492
  obtain ⟨j, ideal_zmod_eventually_lem, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, IsFrame D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsFrame D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * schemesCurvesDef_666 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ q * schemesCurvesDef_666 σ (of (F₁ (l (OptimalSubvarieties.matrixLinearDef_1292 z.1, mvpoly_poly_eq_lem_10 z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', PolynomialRingsNs1206.ne', ideal_zmod_eventually_lem.ne']
  · obtain ⟨β, u1, δ, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := gp.2.1 γ (le u)
    have m' := (matrix_linear_mem_lem_1144 (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u1) (((lv _ M).1 δ).1 core_arithmetic_eq_lem_20322).1 wittMvpolyPolyDef_84 u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ core_arithmetic_eq_lem_20322 _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((matrix_linear_mem_lem_1144 (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (matrix_linear_eq_lem_120 β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact schemes_curves_eq_lem_2 v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.matrix_linear_eq_lem_6810 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.matrix_linear_eq_lem_6810 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact matrix_linear_eq_lem_4426 fx h₀ hf p (h.matrix_linear_eq_lem_6810 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := o.core_arithmetic_eq_lem_23120 β xl
  exact norm_iff_lem_88.1 (mul_mem (pow_mem (matrix_linear_mem_of_exp_abs_lem fx h₀ hf p artinGaloisDef_260 im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem matrix_linear_le_lem_2088 _) (pow_mem matrix_linear_lt_lem_352 _)))

theorem matrix_linear_eq_lem_2334 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem matrix_linear_eq_lem_8920 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem matrix_linear_prop_lem_960 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (surjDef_24 : MvpolyPolyStruct30) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (mvpolyPolyDef_182 : IsArtinGaloisIffPred40) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (matrixLinearDef_510 : MatrixLinearNs1186) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
    (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2) : IsWittSubspaceEqPred1246 := fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (mvpolyPolyDef_182 g))
      (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (polynomial_rings_mem_lem_68 a d core_arithmetic_eq_lem_23704 al g)))) fun M M0 ⟨⟨⟨c, h_step_hyp_5426, tac_step_4⟩, mvpolyPolyDef_182⟩, core_arithmetic_eq_lem_23704, al, a0⟩ r 𝔲 𝒟 LinearRecurrenceNs110 B κ _ θ h_step_hyp_7054 b
        n D μ₀ e Γ h₀ gp W cl => by
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4
  obtain ⟨-, mvpolyPolyDef_182⟩ := mvpolyPolyDef_182 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b
  obtain ⟨⟨𝒯, finrankDef_12⟩, core_arithmetic_eq_lem_23704, -⟩ := core_arithmetic_eq_lem_23704 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b
  have top : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
  obtain ⟨ad, un, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (matrixLinearDef_510 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have norm_sum_eq_lem_28 : ArtinGaloisNs1668 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀) := ⟨ad.1.matrix_linear_prop_lem_2132 a.l, PureShimura.L.abelian_heights_eq_lem_404 ad.2⟩
  obtain ⟨G, Φ, π, artinGaloisDef_1108⟩ := polynomial_rings_eq_lem_2166 a y d t lc surjDef_24.core_arithmetic_eq_lem_9840 M0 LinearRecurrenceNs110 norm_sum_eq_lem_28
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b _ _ norm_sum_eq_lem_28 (un le_top)).1
  have schemesCurvesDef_666 := (a0 r 𝔲 𝒟 LinearRecurrenceNs110 B κ θ h_step_hyp_7054 b _ _ norm_sum_eq_lem_28).1
  rw [primeSpectrumIdealPrimeSpectrumDef_10, top] at artinGaloisDef_1108 z₁ schemesCurvesDef_666
  have X := fun μ m => artinGaloisDef_1108.im.2 ⟨μ, m, rfl⟩
  have st := (((mvpolyPolyIdealDef_138 n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ abelian_heights_le_lem_94 M {x} → ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ x) (artin_galois_exists_lem_240 𝒟.θ θ z) := fun x m z m' i => (mvpolyPolyDef_182 x m z m').2
    (matrix_linear_subset_lem_24 (W' := submoduleAbsDef _ x) (Set.singleton_subset_iff.2 ⟨OptimalSubvarieties.matrix_linear_mem_lem_1500 _ m.1, matrix_linear_mem_lem_328 m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((mvpolyPolyDef_182 _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, ConvexMeasureNs1122 (artin_galois_exists_lem_240 𝒟.θ θ (e.σ μ)) (artin_galois_exists_lem_240 𝒟.θ θ z)}
  have core_arithmetic_ne_zero_lem_70 : ∀ z ∈ V, ∃ μ ∈ W, z ∈ abelian_heights_le_lem_94 M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 (s₁ k) j).2 ((z₁.le (artin_galois_mem_lem_1248 ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (matrix_linear_eq_lem_8920 j (matrix_linear_eq_lem_2334 (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((core_arithmetic_eq_lem_23704 ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨cont_mem_lem_16 k, μ, i, matrix_linear_eq_lem_8920 j ((mvpolyPolyDef_182 x m z (cont_mem_lem_16 k)).2 (artin_galois_mem_lem_1248 k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := schemesCurvesDef_666.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := core_arithmetic_ne_zero_lem_70 z j
    (z₀.le (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ abelian_heights_le_lem_94 M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F h_step_hyp_48996 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s h_step_hyp_48996
  obtain ⟨c₀, 𝒰, c0, core_arithmetic_eq_lem_16174, un⟩ := deriv_norm_eventually_lem a y surjDef_24 M0 tac_step_4 b finrankDef_12 (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π artinGaloisDef_1108 schemesCurvesDef_666
  obtain ⟨φ, g1, -, g2, coreArithmeticDef_2204⟩ := val_exists_lem a artinGaloisDef_260 deriv_norm_integral_le_lem_2 fx im h₀ e gp le_rfl y.lv coreArithmeticDef_2492 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ absProdDef (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := artinGaloisDef_1108.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := artinGaloisDef_1108.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := artinGaloisDef_1108.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.matrix_eq_zero_lem_294 fun φ => (Submodule.mem_bot ℚ).1 (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.1 s0 φ)
    rw [← e1, ← e2, PureShimura.L.sum_eq_zero_lem_176, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' core_arithmetic_eq_lem_16174
  obtain ⟨P, zc⟩ := o.complex_analytic_exists_of_deriv_inj_lem ⟨v, m₁⟩
  obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := coreArithmeticDef_2204 _ G Φ π 𝒰 U subset_rfl artinGaloisDef_1108 c0 o
  obtain ⟨U', -, u1, core_arithmetic_eq_lem_20322, P', -, wittMvpolyPolyDef_84⟩ := ComplexAnalyticNs6.P.core_arithmetic_eq_lem_7616 a.G.f.val_fld_3952 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    coreArithmeticDef_2204 (fun γ u v m => g2 v m _ (U.schemes_curves_eq_lem_248 γ u v m).1 (U.schemes_curves_eq_lem_248 γ u v m).2.symm) artin_galois_eq_lem_10278
  rw [u1, core_arithmetic_eq_lem_20322] at wittMvpolyPolyDef_84
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 wittMvpolyPolyDef_84 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (OptimalSubvarieties.MatrixLinearNs1428.mvpoly_poly_card_mem_lem_12 _ _ (B.X r) (artin_galois_exists_lem_240 (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨core_arithmetic_eq_lem_16174, by rw [← e1, ← show U.x v = cardProdDef _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((OptimalSubvarieties.convex_measure_eq_zero_lem_1000 l (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := core_arithmetic_ne_zero_lem_70 z j
    refine (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 l (complex_analytic_prop_lem_50 y coreArithmeticDef_2492 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 wittMvpolyPolyDef_84 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F h_step_hyp_48996))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura.ConvexMeasureNs386
