import Proofs.ComplexAnalytic.AbAbsLe1194

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.Ab
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064.P
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) {k : ℕ} {f g f' : IsMatrixDetPrimeExistsPred2 D} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {β γ : matrixLinearDef_768 D.n}

theorem core_arithmetic_eventually_of_deriv_inj_lem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem core_arithmetic_eq_lem_25812 {c d : CoreArithmeticNs3204 D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, h_step_hyp_13088, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem matrix_linear_eq_lem_4446 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]

section
include cn
theorem matrix_eq_lem_2122 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k (CombinatoricsGraphNs1064.idealIdealDef D β k f) y = CombinatoricsGraphNs1064.idealIdealDef D (β * γ) k f y := by
  rw [CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_24950, matrix_eq_lem_372, (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 h) hy).2.1, mul_pow, div_div]
theorem core_arithmetic_eq_lem_22528 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ⁻¹ k (CombinatoricsGraphNs1064.idealIdealDef D γ k f) y = f y := by
  rw [matrix_eq_lem_2122 cn (inv_mem h) hy, mul_inv_cancel, CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from MatrixLinearNs642.B.matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn hy, one_pow, div_one]
theorem core_arithmetic_mem_lem_912 (m : D.ArtinGaloisNs1316 3 k f) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 h) hy).1))
end
include K artinGaloisDef_132 in
theorem core_arithmetic_iff_lem_176 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) : matrix_linear_eq_lem_120 D (IsAbsPropPred2 D γ) y = arithmeticAction γ y :=
  (artinGaloisDef_132 D K _ (core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 h)).1 y hy _ ((core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 h)).2.2 y hy)).1

include det_deriv_eq_lem_6
theorem core_arithmetic_iff_lem_472 {c : CoreArithmeticNs3204 D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn artinGaloisDef_132
theorem absDef_436 (d : CoreArithmeticNs3204 D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ d' : CoreArithmeticNs3204 D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (CombinatoricsGraphNs1064.idealIdealDef D γ k f) g → K.J d' k f g := by
  have m := polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 h) d.ok.1
  have a := core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 (inv_mem h))
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [matrix_linear_eq_lem_4446] at matrix_linear_le_lem_2088
  obtain ⟨-, -, -, -, -, -, -, cm, norm_le_lem_972, -⟩ := det_deriv_eq_lem_6 D K t
  obtain ⟨u, u1, -, wittMvpolyPolyDef_84, -, -, -, h_le_hyp_13770⟩ := cm d matrix_linear_le_lem_2088.symm
  refine ⟨u, by rw [u1, t1]; rfl, wittMvpolyPolyDef_84, fun k f g j => h_le_hyp_13770 _ _ _ _ (((norm_le_lem_972 t1).2 _ _ _).2 ⟨matrix_linear_le_lem_2088 ▸ ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [matrix_linear_eq_lem_12402, one_pow, one_smul, matrix_linear_lt_lem_352, diff_on_diff_eq_lem_22, core_arithmetic_iff_lem_176 K artinGaloisDef_132 (inv_mem h) hx]
  exact (core_arithmetic_eq_lem_22528 cn h hx).symm

include artinGaloisDef_260
theorem core_arithmetic_exists_lem_690 (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (measurableDef_2 : IsPolyEqPred8) {r : ℕ} {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (B : ComplexAnalyticNs18 3 k θ) {e : CoreArithmeticNs1920 D.n ℝ} (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) {c d : CoreArithmeticNs3204 D}
    (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (diff_matrix_det_eq_lem : K.CombinatoricsGraphNs80 d k θ θ') : (∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, d.y = arithmeticAction β c.y) ∧
    ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, d.y = arithmeticAction β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * IsAbsPropPred2 D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (CombinatoricsGraphNs1064.idealIdealDef D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := measurableDef_2 D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, polynomial_rings_iff_lem_218, -⟩ := B
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_5848⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.1 i (core_arithmetic_le_lem_2850.trans hy)
  have h_step_hyp_46944 : t.σ = .refl ℂ := by rw [t1, core_arithmetic_le_lem_4728, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, norm_le_lem_972, -⟩ := det_deriv_eq_lem_6 D K t
  obtain ⟨tr, norm_abs_exists_lem_4⟩ := norm_le_lem_972 h_step_hyp_46944
  rw [t2, matrix_linear_le_lem_2088, core_arithmetic_le_lem_3670] at tr norm_abs_exists_lem_4
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.detDef_26 t.h x ^ k) • θ (matrix_linear_eq_lem_120 D t.h x) :=
    (eventually_all.2 fun a => ((norm_abs_exists_lem_4 _ _ _).1 (matrix_linear_eq_lem_1684 _ _ _ _ (IsDerivExistsPred14 a) ((core_arithmetic_le_lem_5848 _ _ _).1 (diff_matrix_det_eq_lem a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [diff_on_diff_eq_lem_22, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, log_sum_prod_exists_lem, -⟩ := artinGaloisDef_132 D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (matrix_linear_eq_lem_120 D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := combinatorics_graph_le_lem_676 hβ
  have law : ∀ x ∈ D.X, θ (arithmeticAction β x) = D.detDef_26 (IsAbsPropPred2 D β) x ^ k • θ x := fun x hx => funext fun l => (polynomial_rings_iff_lem_218 l).2 β hβ x hx
  have μ1 : D.detDef_26 (IsAbsPropPred2 D β) c.y ^ k * (K.lam t ^ k / D.detDef_26 t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := core_arithmetic_eventually_of_deriv_inj_lem (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 d.ok.1).1
    ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (diff_matrix_det_eq_lem (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.matrix_linear_eq_lem_6810.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (arithmeticAction β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => polynomial_rings_mem_lem_578 a))
  have MatrixLinearNs352 := (((cont_deriv_eq_lem_2 K.toComplexAnalyticNs30 (det_norm_ne_zero_lem cn (IsAbsPropPred2 D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((log_sum_prod_exists_lem.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at MatrixLinearNs352
  have a' := core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 (inv_mem hβ))
  have fx := ((tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.2 _ c.ok.1).2 (IsAbsPropPred2 D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.MatrixLinearNs2814.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, MatrixLinearNs352.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 hx
    have matrix_linear_eq_lem_662 : N.IsTensorLiouvilleMemPred2 D t.h x (matrix_linear_eq_lem_120 D t.h x) := (matrix_linear_eq_lem_662 ta).1
    have p1 := (K.bij.2 _ (polynomial_rings_mem_lem_578 a hx)).2.1
    have p2 := (K.bij.2 _ matrix_linear_eq_lem_662.1).2.1
    have matrix_linear_eq_lem_8308 : K.cd (matrix_linear_eq_lem_120 D t.h x) = K.cd (arithmeticAction β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (matrix_linear_eq_lem_120 D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (arithmeticAction β x))) (I l)
      rw [p1, p2, law x hx, matrix_linear_eq_lem_9940, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt matrix_linear_eq_lem_8308).trans p1)] at matrix_linear_eq_lem_662
    have := ((((artinGaloisDef_260 D).2.2 x hx).2.2.2 _ _ ta matrix_linear_eq_lem_662).2.1 _ _ a'.1).1 (a'.2.2 _ matrix_linear_eq_lem_662.1)
    rwa [matrix_linear_eq_lem_4446] at this)
  have he : t.h * e.map ofReal = IsAbsPropPred2 D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show IsAbsPropPred2 D β * IsAbsPropPred2 D β⁻¹ = 1 from (MatrixLinearNs642.B.matrix_linear_eq_lem_8980 β).1, one_mul]
  have hm := fun x hx => ((tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (schemesCurvesDef_654 cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [matrix_linear_prop_lem_1706, map_mul, core_arithmetic_le_lem_4728, RingEquiv.apply_symm_apply, mul_assoc, core_arithmetic_le_lem_5312, mul_one]
  have matrixLinearDef_962 : ∀ A : CoreArithmeticNs1920 D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [matrix_linear_lt_lem_352, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_4728, Matrix.map_mul, matrixLinearDef_962, matrixLinearDef_962, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (IsAbsPropPred2 D β).map d.σ = IsAbsPropPred2 D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -, h_eq_hyp_2792, h_le_hyp_13770⟩ := cm d (matrix_linear_le_lem_2088.trans core_arithmetic_le_lem_3670).symm
    rw [← core_arithmetic_eq_lem_25812 K (c := u) (d := c) (by rw [u1, h_step_hyp_46944, hσ]; rfl) (core_arithmetic_eq_lem_20322.trans t2) (wittMvpolyPolyDef_84.trans hy) (u4.trans H) (det_deriv_eq_lem_6 D K c).1 (h_eq_hyp_2792.trans Λ)]
    refine h_le_hyp_13770 _ _ _ _ ((norm_abs_exists_lem_4 _ _ _).2 ⟨((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, diff_on_diff_eq_lem_22, (hm x hx).1, (hm x hx).2, core_arithmetic_iff_lem_176 K artinGaloisDef_132 hβ hx, CombinatoricsGraphNs1064.idealIdealDef]

theorem core_arithmetic_eq_lem_12564 (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (measurableDef_2 : IsPolyEqPred8) : MatrixStruct100 := fun D K k r θ B e c d θ' matrix_linear_eq_lem_2184 IsDerivExistsPred14 hσ hy diff_matrix_det_eq_lem => by
  obtain ⟨⟨β, h, b⟩, a⟩ := core_arithmetic_exists_lem_690 K cn artinGaloisDef_260 artinGaloisDef_132 det_deriv_eq_lem_6 tensor_liouville_eq_lem measurableDef_2 B matrix_linear_eq_lem_2184 IsDerivExistsPred14 hσ hy diff_matrix_det_eq_lem
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 (((core_arithmetic_exists_lem_690 K cn artinGaloisDef_260 artinGaloisDef_132 det_deriv_eq_lem_6 tensor_liouville_eq_lem measurableDef_2 B matrix_linear_eq_lem_2184 diff_matrix_det_eq_lem hσ.symm hy.symm IsDerivExistsPred14).2
    β⁻¹ (inv_mem h) (by rw [b, matrix_linear_eq_lem_4446])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => core_arithmetic_eq_lem_22528 cn h hx)⟩⟩

end PureShimura.MatrixLinearNs826.Ab
