import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurves846
import Proofs.MatrixLinear.CombinatoricsGraphNs38Matrix722

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.SchemesCurvesNs14 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ConvexMeasureNs1662 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}

theorem SchemesCurvesNs586.schemes_curves_eq_of_diff_lem (h : SchemesCurvesNs586 A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → CoreArithmeticStruct10 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      IsWittSubspacePropPred54 j σ a a' →
      matrixDef_640 Ω a' = z → ∃ c : ℂ, (fun b => σ (combinatoricsGraphDef_348 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, MatrixLinearNs996, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.complex_analytic_eq_lem_676
  obtain ⟨Λ, l1, idealDef_134⟩ := witt_subspace_iff_lem_132 sg
  obtain ⟨linear_recurrence_eq_lem_486, m, m0, linear_recurrence_eq_lem_500⟩ := h.ker
  have ArtinGaloisStruct252 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit MatrixLinearNs996), one_mulVec]
  have h_step_hyp_8384 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit MatrixLinearNs996), one_mulVec]
  have h_surj_hyp_38 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, ArtinGaloisStruct252]⟩
  let S := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (σ : ℂ →+* ℂ) (artin_galois_eq_lem_9052 hσ)
  let S' := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (σ.symm : ℂ →+* ℂ)
    (artin_galois_eq_lem_9052 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).schemesCurvesDef = schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫ y.schemesCurvesDef := fun _ => rfl
  have hS' : ∀ y, (S' y).schemesCurvesDef = schemesCurvesDef_794 (σ.symm : ℂ →+* ℂ) ≫ y.schemesCurvesDef :=
    fun _ => rfl
  have CoreArithmeticNs3092 : ∀ y, S (S' y) = y := fun y => SchemesCurvesPointsNs2.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have abs_ne_zero_lem_124 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ combinatoricsGraphDef_348 4 Ω a = c • matrixDef_642 4 Ω (P a) :=
    fun a =>
    ⟨_, matrix_linear_ne_zero_lem_250 _, hP ▸ sg.complex_analytic_eq_lem_366 4 a⟩
  have cont_eq_lem_108 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : MatrixStruct42 (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) MatrixLinearNs996).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ matrixDef_640 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_10492, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q CoreArithmeticNs3418 hQ using fun i k : CoreArithmeticStruct10 (Fin g) 4 =>
    matrix_linear_prop_lem_262 hu (schemes_curves_prop_lem_620 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (linear_recurrence_eq_lem_500 l hl)))
    (y := fun z => ![matrixDef_642 4 Ω (N⁻¹ *ᵥ z) i,
      matrixDef_642 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 idealDef_134.diff _).comp (cont_eq_lem_108 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := cont_eq_lem_178 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (cont_eq_lem_108 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + matrixDef_640 Ω (m • l) from by
        rw [mulVec_add, ← h_step_hyp_8384 (matrixDef_640 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact CoreArithmeticNs3418 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => sectionValue (u x).schemesCurvesDef U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_eq_hyp_7248 := (hu.artin_galois_prop_lem_1672 U 0).1
  have h_step_hyp_44574 := analytic_prop_of_diff_on_diff_lem h_eq_hyp_7248 (differentiableOn_pi.2 fun i =>
    (hu.artin_galois_prop_lem_1672 U (t i)).2)
  have diff_on_diff_fld : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).schemesCurvesDef ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_step_hyp_44574 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).schemesCurvesDef ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (diff_on_diff_fld C).continuousOn.isOpen_inter_preimage h_eq_hyp_7248 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (h_step_hyp_44574 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (h_eq_hyp_7248.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × MatrixStruct42 (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (mvpoly_poly_eq_lem_1986 : _ = _) => by simp [a1, mvpoly_poly_eq_lem_1986]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    witt_subspace_prop_of_diff_on_diff_lem_2 (schemes_curves_eq_lem_2578
    (witt_subspace_prop_lem_164 sg) σ) G (wittSubspaceDef_940 g)
    (fun z => (h_surj_hyp_38 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (CoreArithmeticNs3092 _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := abs_ne_zero_lem_124 a
      obtain ⟨c', h_ne_zero_hyp_170, hc'⟩ := abs_ne_zero_lem_124 b
      rw [← l1, ← hP, map_sub, ← idealDef_134.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => linear_recurrence_eq_lem_486 (inj_prop_lem_244 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v core_arithmetic_eq_lem_15176 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := idealDef_134.artin_galois_exists_of_mvpoly_poly_lem_26 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := abs_ne_zero_lem_124 a
            refine (schemes_curves_eq_of_mvpoly_poly_lem_16 (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, schemes_curves_eq_of_mvpoly_poly_lem_16 r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) core_arithmetic_eq_lem_15176
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := abs_ne_zero_lem_124 a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (cont_eq_lem_108 N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((ArtinGaloisStruct252 x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (diff_on_diff_fld _).comp (cont_eq_lem_108 N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := abs_ne_zero_lem_124 a
      have m1 : (u (N *ᵥ z)).schemesCurvesDef = schemesCurvesDef_794 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ matrixDef_640 Ω a)).schemesCurvesDef := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        schemes_curves_le_of_scheme_lem_32 (σ : ℂ →+* ℂ) (u (N *ᵥ matrixDef_640 Ω a)).schemesCurvesDef U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_step_hyp_8384]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_step_hyp_8384, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact SchemesCurvesPointsNs2.ext e1

theorem SchemesCurvesNs586.schemes_curves_prop_lem_22 (h : SchemesCurvesNs586 A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    CombinatoricsGraphNs38.IsMatrixPropPred6 Ω j σ (schemesCurvesDef_560 A hσ) :=
      fun x => (h.schemes_curves_eq_of_diff_lem hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((schemes_curves_iff_lem_228 hσ).2 c)⟩

theorem SchemesCurvesNs586.surjective (h : SchemesCurvesNs586 A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, MatrixLinearNs996, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit MatrixLinearNs996), one_mulVec]⟩

theorem schemes_curves_exists_lem_178 (A : SchemesCurvesPointsNs K) (e : artinGaloisDef_782 →+* ℂ)
    (h : schemesCurvesDef_874 A = g) :
    ∃ (Ω : _) (j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e), SchemesCurvesNs586 A Ω j := by
  subst h
  obtain ⟨c⟩ := schemes_curves_eq_lem_2508 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K artinGaloisDef_782))
  have k := schemes_curves_eq_lem_3990 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := matrix_linear_prop_lem_1084 hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := CombinatoricsGraphNs38.matrix_det_prime_exists_lem_2 k h1 h2
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  rw [← hP] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨linear_recurrence_eq_lem_486, m, m0, linear_recurrence_eq_lem_500⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K F M M' : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {B : SchemesCurvesPointsNs F} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : MatrixStruct42 (Fin g) →+ schemesCurvesDef_846 A e}
  {j' : MatrixStruct42 (Fin g') →+ schemesCurvesDef_846 B e} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {Y : MatrixLinearStruct148 M' e ε (Fin g')}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {π' : WittSubspaceStruct296 (Fin g') →+ SchemesCurvesStruct92 B}

private theorem schemes_curves_eq_lem_404 {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : schemesCurvesDef_846 A e} (h : IsOfFinAddOrder Q) :
    schemesCurvesDef_560 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    schemes_curves_eq_lem_2704
    (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl m₀.ne' q
  exact schemes_curves_eq_lem_1816 (RingHom.ext k) _ _ rfl P

theorem SchemesCurvesNs586.schemes_curves_prop_lem_12 (h : SchemesCurvesNs586 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ wittSubspaceDef_940 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem SchemesCurvesNs586.schemes_curves_prop_lem_116 (h : SchemesCurvesNs586 A Ω j) {c : ℂ}
    {θ : WittSubspaceStruct296 (Fin g) → artinGaloisDef_782} (m : MatrixStruct30 e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : schemesCurvesDef_560 A (fun z _ => k z) (j a) = j a') :
    AbelianHeightsNs2.IsPolyMatrixExistsPred (σ ∘ matrixDef_642 4 Ω (matrixDef_640 Ω a))
      (matrixDef_642 4 Ω (matrixDef_640 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, idealDef_134⟩ := witt_subspace_iff_lem_132 s
  obtain ⟨P, hP⟩ := s.complex_analytic_eq_lem_676
  obtain ⟨q, hq⟩ := h.schemes_curves_prop_lem_22 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (combinatoricsGraphDef_348 4 Ω b i)) ≠ 0 :=
    (schemes_curves_eq_lem_2578 (witt_subspace_prop_lem_164 s) σ).ne
  have key : ∀ i l, q (P a') i * matrixDef_642 4 Ω (P a') l = q
    (P a') l * matrixDef_642 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealDef_134.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (abs_eq_lem_900 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := complex_analytic_exists_lem_112 r
    obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := complex_analytic_ne_zero_lem_14 b
    obtain ⟨d, hd⟩ :=
      w _ _ (schemes_curves_eq_lem_404 k (h.schemes_curves_prop_lem_12 n1
      (schemes_curves_iff_lem_82.2 polynomial_rings_not_lem_24))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, combinatoricsGraphDef_348 4 Ω (wittSubspaceDef_998 b) i = c * e (wittSubspaceDef_944 4 ε θ b i) :=
      fun i => by
      rw [← witt_subspace_eq_lem_1398, wittSubspaceDef_944, wittSubspaceDef_944, map_mul, m.ex, m.mvpolyPolyDef_720,
        mul_left_comm]
    have v' := s.complex_analytic_eq_lem_366 4 (wittSubspaceDef_998 b)
    generalize hx : wittSubspaceDef_304 _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ matrix_linear_ne_zero_lem_250 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (idealDef_134.ne (P a'))
  replace hl : matrixDef_642 4 Ω (P a') l ≠ 0 := hl
  have v' := s.complex_analytic_eq_lem_366 4 a
  generalize hx : wittSubspaceDef_304 _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ matrix_linear_ne_zero_lem_250 _)
  have E : σ ∘ matrixDef_642 4 Ω (matrixDef_640 Ω a) =
      (d * q (P a') l / (σ x * matrixDef_642 4 Ω (P a') l)) • matrixDef_642 4 Ω
        (matrixDef_640 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination matrixDef_642 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => idealDef_134.ne (matrixDef_640 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem SchemesCurvesNs586.schemes_curves_eq_of_matrix_lem_22 (h : SchemesCurvesNs586 A Ω j)
    (h' : SchemesCurvesNs586 B Ω' j') {c : ℂ} {θ : WittSubspaceStruct296 (Fin g') →
    artinGaloisDef_782} (m : MatrixStruct30 e Ω' c ε θ)
    {f : schemesCurvesDef_846 A e →+ schemesCurvesDef_846 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', matrixDef_640 Ω' a' = N *ᵥ matrixDef_640 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (schemesCurvesDef_560 A (fun z _ => k z) Q) = schemesCurvesDef_560 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_eq_hyp_7516, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.complex_analytic_eq_lem_676
  obtain ⟨P', hP'⟩ := h'.sg.complex_analytic_eq_lem_676
  obtain ⟨Λ, l1, idealDef_134⟩ := witt_subspace_iff_lem_132 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : AbelianHeightsNs2.ComplexAnalyticNs26 p (matrixDef_642 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, idealDef_134.diff, idealDef_134.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, artin_galois_ne_zero_lem_480 idealDef_134 e, e⟩⟩
      (idealDef_134.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, idealDef_134.core_arithmetic_eq_lem_19028,
    idealDef_134.matrix_linear_exists_lem_198.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have core_arithmetic_eq_zero_lem_70 : ∀ a, p (P' a) = 0 ↔ a ∈ wittSubspaceDef_940 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : schemesCurvesDef_846 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (core_arithmetic_eq_zero_lem_70 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have matrix_le_lem_204 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((core_arithmetic_eq_zero_lem_70 a).1 ((hκ a).symm.trans z))]
  have matrix_linear_eq_zero_lem_412 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.combinatorics_graph_eq_lem_462 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (schemesCurvesDef_560 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv matrix_linear_eq_zero_lem_412)
      ⟨κ.comp (schemesCurvesDef_560 B fun z _ => k z), fun R z =>
        (congrArg κ (schemes_curves_eq_lem_404 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, matrix_le_lem_204 R z⟩))).trans z⟩⟩
  have sp := (schemes_curves_eq_lem_3990 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_eq_hyp_7516.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    matrix_eq_of_submodule_lem_14 hu sp em em kf (artin_galois_eq_lem_9052 fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (schemesCurvesDef_560 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.schemes_curves_prop_lem_116 m k q.symm
    obtain ⟨y, sumDef_200, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 sumDef_200, by rw [e1, e2, smul_smul]⟩
  have z := schemes_curves_eq_zero_of_submodule_lem_2 sp em.complex_analytic_eq_lem_382 (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (schemes_curves_eq_lem_404 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, schemes_curves_eq_lem_404 k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (schemesCurvesDef_560 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := matrix_le_lem_204 _ this
  simp only [smul_sub, ← map_nsmul, CombinatoricsGraphNs38.matrix_linear_eq_lem_13662 n0] at this
  exact (sub_eq_zero.1 this).symm

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end
