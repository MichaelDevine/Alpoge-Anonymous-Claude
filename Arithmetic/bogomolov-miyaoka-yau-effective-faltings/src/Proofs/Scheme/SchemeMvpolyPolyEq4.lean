import Proofs.Scheme.SchemeMvpolyMatrix
import Proofs.Matrix.MatrixLinearMapRingHom16

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs125 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5192 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}

theorem AuxNs4145.complex_deriv_eq_lem_30 (h : AuxNs4145 A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → auxDef_246 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      ringHomAlgHomComplexDef_24 j σ a a' →
      matrixComplexDef_131 Ω a' = z → ∃ c : ℂ, (fun b => σ (auxDef_6720 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, aux_sym_3759, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.complex_eq_lem_496
  obtain ⟨Λ, l1, aux_sym_4982⟩ := ring_hom_complex_iff_lem_11 sg
  obtain ⟨aux_sym_5336, m, m0, aux_sym_5555⟩ := h.ker
  have aux_sym_4414 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit aux_sym_3759), one_mulVec]
  have h_step_7375 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit aux_sym_3759), one_mulVec]
  have h_step_27279 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, aux_sym_4414]⟩
  let S := AuxNs5425.ringHomDef_94 A (σ : ℂ →+* ℂ) (ring_hom_alg_hom_eq_lem_42 hσ)
  let S' := AuxNs5425.ringHomDef_94 A (σ.symm : ℂ →+* ℂ)
    (ring_hom_alg_hom_eq_lem_42 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).schemeRingHomDef = schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ y.schemeRingHomDef := fun _ => rfl
  have hS' : ∀ y, (S' y).schemeRingHomDef = schemeRingHomDef_28 (σ.symm : ℂ →+* ℂ) ≫ y.schemeRingHomDef :=
    fun _ => rfl
  have aux_sym_8373 : ∀ y, S (S' y) = y := fun y => AuxNs5425.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have aux_sym_4032 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ auxDef_6720 4 Ω a = c • matrixComplexDef_132 4 Ω (P a) :=
    fun a =>
    ⟨_, ne_zero_of_complex_lem_14 _, hP ▸ sg.aux_eq_lem_5758 4 a⟩
  have aux_sym_2809 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : auxDef_5114 (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) aux_sym_3759).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ matrixComplexDef_131 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_556, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q aux_sym_9284 hQ using fun i k : auxDef_246 (Fin g) 4 =>
    mvpoly_complex_ne_zero_of_ring_hom_lem_2 hu (of_complex_lem_344 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (aux_sym_5555 l hl)))
    (y := fun z => ![matrixComplexDef_132 4 Ω (N⁻¹ *ᵥ z) i,
      matrixComplexDef_132 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 aux_sym_4982.diff _).comp (aux_sym_2809 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := complex_continuous_eq_lem_6 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (aux_sym_2809 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + matrixComplexDef_131 Ω (m • l) from by
        rw [mulVec_add, ← h_step_7375 (matrixComplexDef_131 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact aux_sym_9284 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => aux_sym_3936 (u x).schemeRingHomDef U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have h_step_41578 := (hu.aux_sym_5811 U 0).1
  have h_step_39366 := complex_of_deriv_lem_2 h_step_41578 (differentiableOn_pi.2 fun i =>
    (hu.aux_sym_5811 U (t i)).2)
  have aux_sym_3552 : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).schemeRingHomDef ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (h_step_39366 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).schemeRingHomDef ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (aux_sym_8407 : _ = _) => by simp [a1, aux_sym_8407]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    complex_deriv_eq_of_coeff_lem_2 (of_complex_lem_576
    (aux_lem_5580 sg) σ) G (auxDef_12532 g)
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
    (fun a (ha : _ = _) => aux_sym_5336 (injective_of_ring_hom_lem_10 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v aux_sym_6589 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := aux_sym_4982.complex_eq_of_mvpoly_eval_lem_5 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := aux_sym_4032 a
            refine (eval_eq_of_mvpoly_complex_lem_3 (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, eval_eq_of_mvpoly_complex_lem_3 r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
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
    (fun i k => (p i k).map (RingHom.pi ev))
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
      have m1 : (u (N *ᵥ z)).schemeRingHomDef = schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ matrixComplexDef_131 Ω a)).schemeRingHomDef := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        le_of_scheme_ring_hom_lem (σ : ℂ →+* ℂ) (u (N *ᵥ matrixComplexDef_131 Ω a)).schemeRingHomDef U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [h_step_7375]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, h_step_7375, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact AuxNs5425.ext e1

theorem AuxNs4145.of_complex_lem_9 (h : AuxNs4145 A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    AuxNs446.matrixComplexDerivDef_3 Ω j σ (ringHomComplexDef_41 A hσ) :=
      fun x => (h.complex_deriv_eq_lem_30 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((aux_iff_lem_1867 hσ).2 c)⟩

theorem AuxNs4145.surjective (h : AuxNs4145 A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, aux_sym_3759, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit aux_sym_3759), one_mulVec]⟩

theorem exists_of_ring_hom_complex_lem_5 (A : AuxNs4790 K) (e : auxDef_6726 →+* ℂ)
    (h : auxDef_14242 A = g) :
    ∃ (Ω : _) (j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e), AuxNs4145 A Ω j := by
  subst h
  obtain ⟨c⟩ := aux_lem_20305 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K auxDef_6726))
  have k := aux_lem_32552 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := matrix_complex_eq_of_ring_hom_lem hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, aux_sym_5336, aux_sym_5555, -⟩ := AuxNs446.matrix_det_ne_zero_lem_43 k h1 h2
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  rw [← hP] at aux_sym_5336 aux_sym_5555
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨aux_sym_5336, m, m0, aux_sym_5555⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5197 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}

private theorem eq_of_complex_lem_110 {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : ringHomAlgHomComplexDef_26 A e} (h : IsOfFinAddOrder Q) :
    ringHomComplexDef_41 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    eq_of_ring_hom_alg_hom_lem_34
    (aux_lem_12413 aux_lem_20477) rfl m₀.ne' q
  exact eq_of_ring_hom_lem_211 (RingHom.ext k) _ _ rfl P

theorem AuxNs4145.aux_lem_424 (h : AuxNs4145 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ auxDef_12532 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem AuxNs4145.of_complex_lem_60 (h : AuxNs4145 A Ω j) {c : ℂ}
    {θ : auxDef_12653 (Fin g) → auxDef_6726} (m : MatrixRingHomComplexStruct e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : ringHomComplexDef_41 A (fun z _ => k z) (j a) = j a') :
    AuxNs43.complexDef_224 (σ ∘ matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω a))
      (matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, aux_sym_4982⟩ := ring_hom_complex_iff_lem_11 s
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  obtain ⟨q, hq⟩ := h.of_complex_lem_9 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (auxDef_6720 4 Ω b i)) ≠ 0 :=
    (of_complex_lem_576 (aux_lem_5580 s) σ).ne
  have key : ∀ i l, q (P a') i * matrixComplexDef_132 4 Ω (P a') l = q
    (P a') l * matrixComplexDef_132 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (aux_sym_4982.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (aux_lem_19598 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := aux_eq_lem_14696 r
    obtain ⟨n, n1, aux_sym_6544⟩ := aux_ne_zero_lem_182 b
    obtain ⟨d, hd⟩ :=
      w _ _ (eq_of_complex_lem_110 k (h.aux_lem_424 n1
      (aux_iff_lem_647.2 aux_sym_6544))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, auxDef_6720 4 Ω (aux_sym_10426 b) i = c * e (auxDef_12635 4 ε θ b i) :=
      fun i => by
      rw [← aux_eq_lem_6559, auxDef_12635, auxDef_12635, map_mul, m.ex, m.aux_sym_5344,
        mul_left_comm]
    have v' := s.aux_eq_lem_5758 4 (aux_sym_10426 b)
    generalize hx : complexExpDef_7 _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ ne_zero_of_complex_lem_14 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (aux_sym_4982.ne (P a'))
  replace hl : matrixComplexDef_132 4 Ω (P a') l ≠ 0 := hl
  have v' := s.aux_eq_lem_5758 4 a
  generalize hx : complexExpDef_7 _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ ne_zero_of_complex_lem_14 _)
  have E : σ ∘ matrixComplexDef_132 4 Ω (matrixComplexDef_131 Ω a) =
      (d * q (P a') l / (σ x * matrixComplexDef_132 4 Ω (P a') l)) • matrixComplexDef_132 4 Ω
        (matrixComplexDef_131 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination matrixComplexDef_132 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => aux_sym_4982.ne (matrixComplexDef_131 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem AuxNs4145.eq_of_matrix_complex_lem_119 (h : AuxNs4145 A Ω j)
    (h' : AuxNs4145 B Ω' j') {c : ℂ} {θ : auxDef_12653 (Fin g') →
    auxDef_6726} (m : MatrixRingHomComplexStruct e Ω' c ε θ)
    {f : ringHomAlgHomComplexDef_26 A e →+ ringHomAlgHomComplexDef_26 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', matrixComplexDef_131 Ω' a' = N *ᵥ matrixComplexDef_131 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (ringHomComplexDef_41 A (fun z _ => k z) Q) = ringHomComplexDef_41 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, h_step_43083, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨P', hP'⟩ := h'.sg.complex_eq_lem_496
  obtain ⟨Λ, l1, aux_sym_4982⟩ := ring_hom_complex_iff_lem_11 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : AuxNs43.AuxNs1149 p (matrixComplexDef_132 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, aux_sym_4982.diff, aux_sym_4982.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, ne_zero_of_complex_lem_53 aux_sym_4982 e, e⟩⟩
      (aux_sym_4982.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, aux_sym_4982.aux_sym_8220,
    aux_sym_4982.aux_sym_1588.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have aux_sym_874 : ∀ a, p (P' a) = 0 ↔ a ∈ auxDef_12532 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : ringHomAlgHomComplexDef_26 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (aux_sym_874 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have aux_sym_8706 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((aux_sym_874 a).1 ((hκ a).symm.trans z))]
  have aux_sym_3011 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.aux_sym_1139 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (ringHomComplexDef_41 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv aux_sym_3011)
      ⟨κ.comp (ringHomComplexDef_41 B fun z _ => k z), fun R z =>
        (congrArg κ (eq_of_complex_lem_110 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, aux_sym_8706 R z⟩))).trans z⟩⟩
  have sp := (aux_lem_32552 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ h_step_43083.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    matrix_complex_eq_of_submodule_lem_3 hu sp em em kf (ring_hom_alg_hom_eq_lem_42 fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (ringHomComplexDef_41 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.of_complex_lem_60 m k q.symm
    obtain ⟨y, aux_sym_3129, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 aux_sym_3129, by rw [e1, e2, smul_smul]⟩
  have z := eq_zero_of_submodule_linear_map_lem sp em.aux_lem_12211 (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (eq_of_complex_lem_110 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, eq_of_complex_lem_110 k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (ringHomComplexDef_41 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := aux_sym_8706 _ this
  simp only [smul_sub, ← map_nsmul, AuxNs446.aux_eq_lem_16161 n0] at this
  exact (sub_eq_zero.1 this).symm

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end
