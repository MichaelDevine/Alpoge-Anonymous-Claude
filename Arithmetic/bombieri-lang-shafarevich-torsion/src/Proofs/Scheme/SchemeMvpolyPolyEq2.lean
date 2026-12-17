import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero3
import Proofs.Scheme.SchemeMatrixRingHomLe
import Proofs.Matrix.MatrixLinearMapRingHomIff
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq23
import Proofs.MvPolynomial.MvpolyPolyComplex8
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixLocalizationRingHomLe
import Proofs.MvPolynomial.MvpolyMatrixLocalizationLe
import Proofs.Matrix.MatrixRingHomComplexDefs2
import Proofs.Matrix.MatrixDetFinrankDefs
import Proofs.Matrix.MatrixFilter2
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomEq
import Proofs.Matrix.MatrixDetRingHom3

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ AuxStruct232 A e}
  {j' : V (Fin g') →+ AuxStruct232 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {π' : aux_sym_9092 (Fin g') →+ AuxNs372.AuxStruct92 B}

theorem aux_sym_1065.aux_sym_5811 (h : aux_sym_1065 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → aux_sym_6119 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', aux_sym_10920 j σ a a' →
      aux_sym_5201 Ω a' = z → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, aux_sym_3759, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.aux_lem_29120
  obtain ⟨Λ, l1, aux_sym_4982⟩ := ring_hom_complex_iff_lem_7 sg
  obtain ⟨aux_sym_5336, m, m0, aux_sym_5555⟩ := h.ker
  have aux_sym_4414 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit aux_sym_3759), one_mulVec]
  have h_step_7375 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit aux_sym_3759), one_mulVec]
  have h_step_27279 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, aux_sym_4414]⟩
  let S := AuxNs372.aux_sym_3628.map A (σ : ℂ →+* ℂ) (ring_hom_alg_hom_eq_lem_28 hσ)
  let S' := AuxNs372.aux_sym_3628.map A (σ.symm : ℂ →+* ℂ)
    (ring_hom_alg_hom_eq_lem_28 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).aux_decl_92 = AuxNs372.schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ y.aux_decl_92 := fun _ => rfl
  have hS' : ∀ y, (S' y).aux_decl_92 = AuxNs372.schemeRingHomDef_27 (σ.symm : ℂ →+* ℂ) ≫ y.aux_decl_92 := fun _ => rfl
  have aux_sym_8373 : ∀ y, S (S' y) = y := fun y => AuxNs372.aux_sym_3628.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have aux_sym_4032 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ aux_sym_317 4 Ω a = c • aux_sym_7047 4 Ω (P a) := fun a =>
    ⟨_, ne_zero_of_complex_lem_37 _, hP ▸ sg.aux_eq_lem_3278 4 a⟩
  have aux_sym_2809 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) aux_sym_3759).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ aux_sym_5201 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_304, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q aux_sym_9284 hQ using fun i k : aux_sym_6119 (Fin g) 4 => mvpoly_complex_ne_zero_of_ring_hom_lem hu (of_complex_lem_620 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (aux_sym_5555 l hl)))
    (y := fun z => ![aux_sym_7047 4 Ω (N⁻¹ *ᵥ z) i, aux_sym_7047 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 aux_sym_4982.diff _).comp (aux_sym_2809 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := complex_continuous_eq_lem_3 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (aux_sym_2809 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + aux_sym_5201 Ω (m • l) from by
        rw [mulVec_add, ← h_step_7375 (aux_sym_5201 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact aux_sym_9284 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => AuxNs372.ev (u x).aux_decl_92 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_step_41578 := (hu.aux_sym_5811 U 0).1
  have h_step_39366 := complex_of_deriv_lem_4 h_step_41578 (differentiableOn_pi.2 fun i => (hu.aux_sym_5811 U (t i)).2)
  have aux_sym_3552 : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).aux_decl_92 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_step_39366 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).aux_decl_92 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (aux_sym_3552 C).continuousOn.isOpen_inter_preimage h_step_41578 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (h_step_39366 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (h_step_41578.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (aux_sym_8407 : _ = _) => by simp [a1, aux_sym_8407]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := complex_deriv_eq_of_coeff_lem (of_complex_lem_663 (aux_lem_33308 sg) σ) G (aux_sym_5109 g)
    (fun z => (h_step_27279 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (aux_sym_8373 _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := aux_sym_4032 a
      obtain ⟨c', h_step_5013, hc'⟩ := aux_sym_4032 b
      rw [← l1, ← hP, map_sub, ← aux_sym_4982.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => aux_sym_5336 (AuxNs372.injective_of_ring_hom_lem_3 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v aux_sym_6589 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := aux_sym_4982.aux_decl_184 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := aux_sym_4032 a
            refine (aux_sym_4990.eval_lem (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, aux_sym_4990.eval_lem r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) aux_sym_6589
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := aux_sym_4032 a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (aux_sym_2809 N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((aux_sym_4414 x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (Pi.ringHom ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (aux_sym_3552 _).comp (aux_sym_2809 N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := aux_sym_4032 a
      have m1 : (u (N *ᵥ z)).aux_decl_92 = AuxNs372.schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ aux_sym_5201 Ω a)).aux_decl_92 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := SchemeMatrixNs2.aux_lem_7174 (σ : ℂ →+* ℂ) (u (N *ᵥ aux_sym_5201 Ω a)).aux_decl_92 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_step_7375]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_step_7375, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact AuxNs372.aux_sym_3628.ext e1

theorem aux_sym_1065.aux_decl_295 (h : aux_sym_1065 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.aux_sym_4292 Ω j σ (aux_sym_4629 A hσ) := fun x => (h.aux_sym_5811 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((MatrixLinearMapNs2.aux_iff_lem_1647 hσ).2 c)⟩

theorem aux_sym_1065.aux_sym_1139 (h : aux_sym_1065 A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, aux_sym_3759, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit aux_sym_3759), one_mulVec]⟩

theorem aux_exists_lem_329 (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (h : AuxNs372.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ AuxStruct232 A e), aux_sym_1065 A Ω j := by
  subst h
  obtain ⟨c⟩ := aux_lem_22947 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K aux_sym_4014))
  have k := aux_lem_14224 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := aux_sym_2536 hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, aux_sym_5336, aux_sym_5555, -⟩ := J.matrix_det_ne_zero_lem_39 k h1 h2
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  rw [← hP] at aux_sym_5336 aux_sym_5555
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨aux_sym_5336, m, m0, aux_sym_5555⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end aux_sym_4240.aux_sym_7528

end
