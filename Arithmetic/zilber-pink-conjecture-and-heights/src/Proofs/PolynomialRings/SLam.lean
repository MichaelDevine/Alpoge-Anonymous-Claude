import Proofs.PolynomialRings.SMatrixEq2784

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.S
open Matrix Complex Filter Topology MvPolynomial
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (E CoreArithmeticNs3660 core_arithmetic_mem_lem_278 artin_galois_eq_lem_7100 core_arithmetic_mem_lem_812 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D} {k m r : ℕ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {s : ℂ}

theorem lam (it : IsDiffAnalyticSubmoduleNeZeroPred) (core_arithmetic_eq_lem_9840 : IsBijIffPred) (tensor_liouville_eq_lem : MatrixLinearNs1772) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (sp : IsMatrixLinearEventuallyPred32) (un : MatrixStruct100) : IsPolynomialRingsExistsPred70 := by
  intro D K k r θ bs σ θ' h
  obtain ⟨e, he, -⟩ := tensor_liouville_eq_lem D
  have u : ∀ x d d', ArtinGaloisNs1958 K k θ θ' σ x d → ArtinGaloisNs1958 K k θ θ' σ x d' → K.lam d ^ k = K.lam d' ^ k := fun x d d' a b =>
    (un D K k r θ bs e d' d θ' he b.2.2 (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm) a.2.2).1
  have J := fun c => (core_arithmetic_eq_lem_9840 D K c).2.2.2.1
  refine fun x d x' d' a b => isPreconnected_connectedComponentIn.induction₂ (fun x x' => ∀ d d', ArtinGaloisNs1958 K k θ θ' σ x d →
    ArtinGaloisNs1958 K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k) (fun x hx => ?_) (fun _ y _ _ v _ p q d d' a b =>
      let ⟨c, w⟩ := h y v; (p d c a w).trans (q c d' w b)) (fun _ _ _ _ p d d' a b => (p d' d b a).symm)
    (a.2.1 ▸ d.ok.2.1) (b.2.1 ▸ d'.ok.2.1) d d' a b
  obtain ⟨c, rfl, rfl, mvpolyPolyDef_950⟩ := h x hx
  obtain ⟨⟨𝒢, -, g1, g2⟩, -⟩ := IsMatrixSumEqPred2 D K k r θ bs
  obtain ⟨⟨m, G⟩, coreArithmeticDef_2204, n⟩ := g2 _ c.ok.1
  choose G' prop_fld_68 using fun a b => (polynomial_rings_prop_lem_664 D K _ _ _ c.ok.1 ((pf D K k r θ bs _ c.ok.1 m).2 G (g1 _ coreArithmeticDef_2204) a b)).1 c rfl
  have t := fun a b => (it D _).2.1 _ hx (J c _ _ _ (prop_fld_68 a b)).2.1
  have n' : (of (G' · · c.y')).det ≠ 0 := fun z => (map_ne_zero c.σ).2 n (by
    rw [c.σ.map_det, show c.σ.mapMatrix (G c.y) = c.s ^ (k * m) • of (G' · · c.y') from
      Matrix.ext fun a b => (J c _ _ _ (prop_fld_68 a b)).2.2.1, det_smul, z, mul_zero])
  have matrix_linear_le_lem_368 : ContinuousWithinAt (fun x => (of (G' · · x)).det) D.X c.y' := (Continuous.matrix_det continuous_id).continuousAt
    |>.comp_continuousWithinAt (continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => (t a b).1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (((Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 hx).eventually ((matrix_linear_le_lem_368.tendsto.eventually_ne n').and
    (eventually_all.2 fun a => eventually_all.2 fun b => (t a b).2.1))).and (K.op.1.eventually_mem (K.bij.2 _ hx).1))
  have op : CoreArithmeticNs112 D (K.pt '' Metric.ball (K.cd c.y') ε) := by
    rintro _ ⟨v, a, rfl⟩
    have b := K.bij.1 v (hε v a).2
    exact ⟨b.1, (Ab.poly_iff_lem_26 K.toComplexAnalyticNs30 b.1).2 (b.2.symm ▸ (Metric.isOpen_ball.eventually_mem a).mono fun w q => ⟨w, q, rfl⟩)⟩
  have m0 : c.y' ∈ K.pt '' Metric.ball (K.cd c.y') ε := ⟨_, Metric.mem_ball_self ε0, (K.bij.2 _ hx).2.1⟩
  refine Eventually.mono (op _ m0).2 fun x' v d d' a b => ?_
  obtain ⟨d'', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, polynomial_rings_exists_lem_690⟩ := (sp D K k r θ bs c θ' m G (fun x => of (G' · · x)) _ (g1 _ coreArithmeticDef_2204) mvpolyPolyDef_950 prop_fld_68 op
    ((convex_ball _ _).isPreconnected.image _ (K.matrix_linear_eq_lem_6810.1.continuousOn.mono fun v a => (hε v a).2)) m0 (fun x v =>
      ⟨fun i => let ⟨d, w⟩ := h x (op x v).1; w.2.1 ▸ (J d _ _ _ (w.2.2 i)).2.1,
        let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.2⟩) x' v).2 d'.y d'.ok.1 (let ⟨w, p, q⟩ := v; q ▸ (hε w p).1.1)
    ⟨d'.s ^ k, pow_ne_zero _ d'.ok.2.2.2.1, funext fun i => b.1 ▸ b.2.1 ▸ (J d' _ _ _ (b.2.2 i)).2.2.1⟩
  exact (u _ _ _ a ⟨rfl, rfl, mvpolyPolyDef_950⟩).trans (polynomial_rings_exists_lem_690.symm.trans (u _ _ _ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ b))

end PureShimura.MatrixLinearNs826.S
