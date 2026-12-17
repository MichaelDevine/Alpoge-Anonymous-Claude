import Proofs.Polynomial.PolyMatrixDetEq65

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2466
open Matrix Complex Filter Topology NormedSpace
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4 aux_sym_2164 aux_lem_273)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_sym_7565 E aux_eq_lem_16433)
open aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 (AuxNs5896)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {ξ η Z Z' : aux_sym_3583 D.n ℂ} {G : aux_sym_5046 D.n ℂ}

def aux_sym_8942 (A B : aux_sym_5046 D.n ℂ) : N.aux_sym_6047 D.n →L[ℂ] N.aux_sym_6047 D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem complex_eq_lem_95 (A B M : aux_sym_5046 D.n ℂ) : aux_sym_8942 A B M = (A * M * B : aux_sym_5046 D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem complex_deriv_lem_16 (A : aux_sym_5046 D.n ℂ) : HasDerivAt (F := N.aux_sym_6047 D.n) (fun t : ℂ => (exp (t • A) : aux_sym_5046 D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem aux_sym_5632 (Z : aux_sym_3583 D.n ℂ) : ∃ γ : ℂ → aux_sym_5046 D.n ℂ, γ 0 = 1 ∧ (∀ t, AuxNs120 D (γ t)) ∧
    HasDerivAt (F := N.aux_sym_6047 D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.aux_sym_8511]
    exact ⟨isUnit_det_of_right_inverse (L.exp_eq_lem_88 _), L.exp_lem_16 _⟩, complex_deriv_lem_16 _⟩
theorem aux_sym_6847 : D.co x x = 0 := by
  rw [AuxStruct54.co, show D.pm x *ᵥ aux_sym_135 x = 0 from N.MatrixDetNs5.aux_eq_zero_lem_293 (N.MatrixDetNs5.aux_sym_6513 _), mulVec_zero, smul_zero]
theorem aux_eq_lem_1009 : D.e2 0 = 1 := by rw [AuxStruct54.e2, L.aux_eq_zero_lem_1359]; simp
theorem eq_of_complex_lem_1015 (G : aux_sym_5046 D.n ℂ) (x : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 G x = D.aux_sym_9256 (G * E D x) D.y₀ := by
  rw [AuxStruct54.aux_sym_9256, AuxStruct54.aux_sym_9256, aux_sym_6847, aux_eq_lem_1009, mul_one, mul_assoc _ G]
theorem complex_analytic_of_norm_lem_7 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → aux_sym_5046 D.n ℂ} {p : F} (h : aux_sym_5904 (subalgebraComplexAnalyticDef_2 p) A)
    (x : aux_sym_3583 D.n ℝ) : AnalyticAt ℂ (fun q => D.aux_sym_9256 (A q) x) p :=
  AuxNs5896.det (𝕜 := ℂ) (((((aux_sym_5904.const _).mul h).mul (aux_sym_5904.const _)).mul (aux_sym_5904.const _)).add (aux_sym_5904.const _))

variable (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238)
include ch aux_sym_1524
theorem deriv_of_complex_lem_46 {γ : ℂ → aux_sym_5046 D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.aux_sym_6047 D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.aux_sym_9256 (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_trace_lem (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((aux_sym_8942 (D.aux_sym_68 D.y₀) (E D x * D.aux_sym_68 D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.aux_sym_68 D.y₀ : aux_sym_5046 D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (aux_sym_7565 ch aux_sym_1524 hx).2.2, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150, add_sub_cancel])
      (congrArg (fun M : aux_sym_5046 D.n ℂ => M + (1 - D.aux_sym_68 D.y₀)) (complex_eq_lem_95 _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (complex_eq_lem_95 _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : aux_sym_5046 D.n ℂ => det (M + (1 - D.aux_sym_68 D.y₀)))
      ((mul_assoc _ _ _).trans (complex_eq_lem_95 _ _ _).symm))
theorem aux_sym_1558 (hx : x ∈ D.X) (a : AuxNs120 D G) : complexDef_122 D G x y ↔ complexDef_122 D (G * E D x) D.y₀ y :=
  (((aux_sym_1524 D).2.2 _ aux_sym_4150).2.2.2 _ _ (aux_sym_7565 ch aux_sym_1524 hx).1 (aux_sym_7565 ch aux_sym_1524 hx).2.1).2.1 _ _ a

variable (aux_sym_6407 : N.auxDef_13518)
include aux_sym_6407
theorem aux_decl_327 (a : AuxNs120 D G) (t : complexDef_122 D G D.y₀ y) : ∃ Ψ : N.aux_sym_6047 D.n → aux_sym_3583 D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : aux_sym_5046 D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, AuxNs120 D M → ∃ y' ∈ O, complexDef_122 D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, aux_sym_1240, b, h⟩ := aux_sym_6407 D _ aux_sym_4150 _ aux_sym_4150
  obtain ⟨_, -, -, h'⟩ := aux_sym_6407 D _ aux_sym_4150 _ t.1
  have hy := t.1
  have i := aux_eq_lem_9107 ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := aux_sym_7565 ch aux_sym_1524 hy
  have aux_sym_10146 := aux_lem_273 c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : aux_sym_8942 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : aux_sym_5046 D.n ℂ) := by
    rw [complex_eq_lem_95, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((aux_sym_1524 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (aux_sym_8942 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (aux_sym_1240.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : aux_sym_5046 D.n ℂ))) e).mpr aux_sym_1240.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (aux_sym_8942 _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : aux_sym_5046 D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, aux_sym_10146.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : aux_sym_5046 D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((complex_eq_lem_95 _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : aux_sym_5046 D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M aux_sym_1323 aux_sym_1492 aux_sym_2996
  have a1 := aux_sym_2164 (aux_sym_2164 aux_sym_10146 aux_sym_2996) (aux_sym_2164 (aux_lem_273 a u) c1)
  have a2 := aux_sym_2164 aux_sym_2996 (aux_lem_273 a u)
  obtain ⟨z, -, aux_sym_2778, y2⟩ := aux_sym_1323 a1
  obtain ⟨y', o, t', -⟩ := aux_sym_1492 a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ aux_sym_4150 _ _ a t _ _ a2).1 t',
    (aux_eq_lem_1995 ch ((aux_sym_1558 ch aux_sym_1524 aux_sym_2778.1 c1).1 ((m _ aux_sym_4150 _ _ a1 aux_sym_2778 _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (complex_eq_lem_95 _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (aux_sym_1558 ch aux_sym_1524 hy a2).1 t'
  · rw [← mulVec_mulVec, aux_eq_lem_14637 (aux_sym_1175 ch aux_sym_2778.1), mulVec_add, mulVec_smul, aux_eq_lem_14637 (aux_sym_1175 ch hy), aux_eq_lem_300 (aux_sym_1175 ch hy) (aux_sym_1175 ch aux_sym_2778.1),
      smul_add, add_assoc]
  · rw [mulVec_add, aux_sym_1175 ch hy, aux_sym_1175 ch aux_sym_2778.1]
theorem aux_decl_104 {γ : ℂ → aux_sym_5046 D.n ℂ} (aux_sym_6713 : γ 0 = 1) (ga : ∀ s, AuxNs120 D (γ s)) (aux_sym_1573 : HasDerivAt (F := N.aux_sym_6047 D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → aux_sym_3583 D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, complexDef_122 D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := aux_sym_7565 ch aux_sym_1524 hx
  obtain ⟨Φ, p1, p2, aux_sym_838⟩ := aux_decl_327 ch aux_sym_1524 aux_sym_6407 c1 c2
  have d1 := (aux_sym_8942 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 aux_sym_1573
  have e1 : E D x = 1 * γ 0 * E D x := by rw [aux_sym_6713, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : aux_sym_5046 D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (aux_sym_838 O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (aux_sym_838 _ univ_mem).self_of_nhds c1
    exact ((((aux_sym_1524 D).2.2 _ aux_sym_4150).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (aux_sym_2164 (aux_sym_2164 N.MatrixDetNs5.aux_lem_2885 (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (aux_sym_1558 ch aux_sym_1524 hx (ga s)).2 r1, r2⟩
theorem aux_sym_47 (hx : x ∈ D.X) (a : AuxNs120 D G) (t : complexDef_122 D G x y) : ∃ ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, complexDef_122 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.aux_sym_9256 (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.aux_sym_9256 G x := by
  obtain ⟨Ψ, aux_sym_1323, -, aux_sym_4257⟩ := aux_decl_327 ch aux_sym_1524 aux_sym_6407 (aux_sym_2164 a (aux_sym_7565 ch aux_sym_1524 hx).1) ((aux_sym_1558 ch aux_sym_1524 hx a).1 t)
  have aux_sym_9551 : aux_sym_5904 (subalgebraComplexAnalyticDef_2 (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (aux_sym_5904.const _).mul (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 analyticAt_id))
  obtain ⟨ψ, aux_sym_5420, mv⟩ : ∃ ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, complexDef_122 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, aux_sym_1323.comp_of_eq aux_sym_9551.aux_sym_5420 rfl, fun O hO => ?_⟩
    filter_upwards [(aux_sym_9551.aux_sym_5420.continuousAt.tendsto.comp (tendsto_nhds_lem_259 ch hx)).eventually (aux_sym_4257 O hO), self_mem_nhdsWithin] with x' q h
    exact (q (aux_sym_2164 a (aux_sym_7565 ch aux_sym_1524 h).1)).imp fun y' r => ⟨r.1, (aux_sym_1558 ch aux_sym_1524 h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, aux_sym_5420, mv, fun Z => ?_⟩
  obtain ⟨γ, aux_sym_6713, ga, aux_sym_1573⟩ := aux_sym_5632 Z
  have u := mul_nonsing_inv _ a.1
  have h_step_34184 : G * γ 0 * G⁻¹ = 1 := by rw [aux_sym_6713, mul_one, u]
  have aux_sym_4305 := fun s => aux_sym_2164 (aux_sym_2164 a (ga s)) (aux_lem_273 a u)
  have aux_sym_8178 : HasDerivAt (F := N.aux_sym_6047 D.n) (fun s => (G * γ s * G⁻¹ : aux_sym_5046 D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((aux_sym_8942 G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 aux_sym_1573).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := aux_decl_104 ch aux_sym_1524 aux_sym_6407 aux_sym_6713 ga aux_sym_1573 hx
  obtain ⟨c', -, h_step_32550, h_step_50143⟩ := aux_decl_104 ch aux_sym_1524 aux_sym_6407 (γ := fun s => G * γ s * G⁻¹) h_step_34184 aux_sym_4305 aux_sym_8178 t.1
  have m := ((aux_sym_1524 D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.aux_sym_9256 (G * D.e2 (c s)) D.y₀ * D.aux_sym_9256 (γ s) x = D.aux_sym_9256 (G * γ s * G⁻¹) y * D.aux_sym_9256 G x := by
    filter_upwards [ce _ (mv _ univ_mem), h_step_50143 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, aux_sym_7098, aux_sym_9858⟩ ⟨y'', _, aux_sym_4813, aux_sym_2697⟩
    have aux_sym_6329 := ((m _ _ a t).2.1 _ _ (aux_sym_4305 s)).1 aux_sym_4813
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at aux_sym_6329
    rw [← aux_sym_9858, ← s2, ← aux_sym_2697, ← eq_of_complex_lem_1015, ← aux_eq_lem_16433 ch aux_sym_1524 hx (ga s) aux_sym_7098, ← aux_eq_lem_16433 ch aux_sym_1524 hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (aux_sym_2164 a (ga s)) aux_sym_6329).1 y' (((m _ _ (ga s) aux_sym_7098).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(aux_sym_5420.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (h_step_32550.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((complex_analytic_of_norm_lem_7 aux_sym_9551 D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (deriv_of_complex_lem_46 ch aux_sym_1524 aux_sym_6713 aux_sym_1573 hx)).unique (((deriv_of_complex_lem_46 ch aux_sym_1524 (γ := fun s => G * γ s * G⁻¹) h_step_34184 aux_sym_8178 t.1).mul_const
      (D.aux_sym_9256 G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← eq_of_complex_lem_1015] at this
  rw [aux_sym_6713, aux_eq_lem_13875 ch aux_sym_1524 hx] at this
  linear_combination this

end aux_sym_6671.aux_sym_2962.AuxNs2466
