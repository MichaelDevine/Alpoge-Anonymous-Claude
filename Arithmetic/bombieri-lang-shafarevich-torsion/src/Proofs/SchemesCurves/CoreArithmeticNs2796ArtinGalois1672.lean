import Proofs.WittSubspace.TAbsExists308
import Proofs.SchemesCurves.TWittSubspaceEq
import Proofs.SchemesCurves.TSchemesCurvesIff
import Proofs.SchemesCurves.TAbsExists110
import Proofs.WittSubspace.TMvpolyPolyEq
import Proofs.WittSubspace.TWittSubspace234
import Proofs.SchemesCurves.TSchemesCurvesFrequently
import Proofs.SchemesCurves.TSchemesCurvesFrequentlyPart2
import Proofs.CoreArithmetic.JMatrixLinearNs774
import Proofs.MatrixLinear.JMatrixLinearNs674
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEqPart2
import Proofs.ArtinGalois.SchemesCurvesNs36ArtinGaloisEq
import Proofs.SchemesCurves.CoreArithmeticNs2796CoreArithmeticNs2664

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K F M M' : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {B : SchemesCurvesNs602 F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
  {j' : V (Fin g') →+ CoreArithmeticNs2664 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {π' : PolynomialRingsStruct384 (Fin g') →+ SchemesCurvesNs36.CoreArithmeticNs1034 B}

theorem SchemesCurvesNs116.artin_galois_prop_lem_1672 (h : SchemesCurvesNs116 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → MatrixLinearNs1568 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', MatrixLinearNs2886 j σ a a' →
      convex_measure_exists_lem_240 Ω a' = z → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, MatrixLinearNs996, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.polynomial_rings_prop_lem_1754
  obtain ⟨Λ, l1, idealDef_134⟩ := witt_subspace_iff_lem_84 sg
  obtain ⟨linear_recurrence_eq_lem_486, m, m0, linear_recurrence_eq_lem_500⟩ := h.ker
  have ArtinGaloisStruct252 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit MatrixLinearNs996), one_mulVec]
  have h_step_hyp_8384 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit MatrixLinearNs996), one_mulVec]
  have h_surj_hyp_38 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, ArtinGaloisStruct252]⟩
  let S := SchemesCurvesNs36.ArtinGaloisNs1088.map A (σ : ℂ →+* ℂ) (artin_galois_eq_lem_5448 hσ)
  let S' := SchemesCurvesNs36.ArtinGaloisNs1088.map A (σ.symm : ℂ →+* ℂ)
    (artin_galois_eq_lem_5448 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).artinGaloisDef_16 = SchemesCurvesNs36.specMap (σ : ℂ →+* ℂ) ≫ y.artinGaloisDef_16 := fun _ => rfl
  have hS' : ∀ y, (S' y).artinGaloisDef_16 = SchemesCurvesNs36.specMap (σ.symm : ℂ →+* ℂ) ≫ y.artinGaloisDef_16 := fun _ => rfl
  have CoreArithmeticNs3092 : ∀ y, S (S' y) = y := fun y => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have abs_ne_zero_lem_124 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ suppCoeffDef 4 Ω a = c • abelianHeightsDef_556 4 Ω (P a) := fun a =>
    ⟨_, matrix_linear_ne_zero_lem_362 _, hP ▸ sg.complex_analytic_eq_lem_190 4 a⟩
  have cont_eq_lem_108 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) MatrixLinearNs996).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ convex_measure_exists_lem_240 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5394, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q CoreArithmeticNs3418 hQ using fun i k : MatrixLinearNs1568 (Fin g) 4 => schemes_curves_prop_lem_132 hu (schemes_curves_prop_lem_1096 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (linear_recurrence_eq_lem_500 l hl)))
    (y := fun z => ![abelianHeightsDef_556 4 Ω (N⁻¹ *ᵥ z) i, abelianHeightsDef_556 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 idealDef_134.diff _).comp (cont_eq_lem_108 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := cont_eq_lem_92 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (cont_eq_lem_108 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + convex_measure_exists_lem_240 Ω (m • l) from by
        rw [mulVec_add, ← h_step_hyp_8384 (convex_measure_exists_lem_240 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact CoreArithmeticNs3418 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => SchemesCurvesNs36.ev (u x).artinGaloisDef_16 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_eq_hyp_7248 := (hu.artin_galois_prop_lem_1672 U 0).1
  have h_step_hyp_44574 := analytic_prop_of_diff_on_diff_lem_2 h_eq_hyp_7248 (differentiableOn_pi.2 fun i => (hu.artin_galois_prop_lem_1672 U (t i)).2)
  have diff_on_diff_fld : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_step_hyp_44574 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).artinGaloisDef_16 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (mvpoly_poly_eq_lem_1986 : _ = _) => by simp [a1, mvpoly_poly_eq_lem_1986]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := witt_subspace_prop_of_diff_on_diff_lem (schemes_curves_eq_lem_2880 (witt_subspace_eq_lem_3548 sg) σ) G (CoreArithmeticNs1946 g)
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
    (fun a (ha : _ = _) => linear_recurrence_eq_lem_486 (SchemesCurvesNs36.inj_prop_lem_106 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v core_arithmetic_eq_lem_15176 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := idealDef_134.submodule_mem_lem_6 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := abs_ne_zero_lem_124 a
            refine (MatrixLinearNs1282.matrix_linear_eq_lem_136 (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, MatrixLinearNs1282.matrix_linear_eq_lem_136 r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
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
    (fun i k => (p i k).map (Pi.ringHom ev))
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
      have m1 : (u (N *ᵥ z)).artinGaloisDef_16 = SchemesCurvesNs36.specMap (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ convex_measure_exists_lem_240 Ω a)).artinGaloisDef_16 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := SchemesCurvesNs458.witt_subspace_eq_lem_746 (σ : ℂ →+* ℂ) (u (N *ᵥ convex_measure_exists_lem_240 Ω a)).artinGaloisDef_16 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_step_hyp_8384]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_step_hyp_8384, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact SchemesCurvesNs36.ArtinGaloisNs1088.ext e1

theorem SchemesCurvesNs116.IsCombinatoricsGraphNePred (h : SchemesCurvesNs116 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.CoreArithmeticNs1670 Ω j σ (val_lt_lem_128 A hσ) := fun x => (h.artin_galois_prop_lem_1672 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((SchemesCurvesNs546.schemes_curves_iff_lem_194 hσ).2 c)⟩

theorem SchemesCurvesNs116.combinatorics_graph_eq_lem_462 (h : SchemesCurvesNs116 A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, MatrixLinearNs996, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.polynomial_rings_prop_lem_1754
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit MatrixLinearNs996), one_mulVec]⟩

theorem artin_galois_not_lem_34 (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) (h : SchemesCurvesNs36.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ CoreArithmeticNs2664 A e), SchemesCurvesNs116 A Ω j := by
  subst h
  obtain ⟨c⟩ := schemes_curves_eq_lem_2772 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K AlgebraicNumbers))
  have k := schemes_curves_eq_lem_1756 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := schemes_curves_prop_lem_330 hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := J.matrix_det_prime_exists_lem k h1 h2
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  rw [← hP] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨linear_recurrence_eq_lem_486, m, m0, linear_recurrence_eq_lem_500⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
