import Proofs.ArtinGalois.PArtinGaloisDet

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem WittSubspaceNs8)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N : ℕ} {c : MatrixLinearNs44 μ n} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ψ : T.F →+* μ.M} {x : T.X}

theorem polynomial_rings_ne_zero_lem_376 (o : ArtinGaloisNs300 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem polynomial_rings_eq_lem_5652 (a : SchemesCurvesNs4 m n) (h : T.ev x a.u ≠ 0) : a.ArtinGaloisNs846 x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem polynomial_rings_mem_lem_228 (a : SchemesCurvesNs4 m n) : a.u ∈ T.polynomial_rings_exists_lem m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := AlgebraicNumbers) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin AlgebraicNumbers (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem artin_galois_eq_of_mvpoly_poly_lem_166 (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) {a : SchemesCurvesNs4 m n} {ε} (h : a.ArtinGaloisNs1958 x ε) (f : a.A) : PolynomialRingsNs1928 μ (o.pr x) (ψ f) (ε f) :=
  (abs_exists_lem_148.val _ _ _).1 (tensor_liouville_eq_zero_lem_4 (h.2 f))
theorem cont_eq_lem_262 (K : CoreArithmeticNs812 D) (o : ArtinGaloisNs300 T D) {j : ℕ} {u : T.R} (h : T.PolynomialRingsNs64 j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.val_lt_lem_294 u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact CombinatoricsGraphNs1064.P.cont_deriv_eq_lem_2 K.toComplexAnalyticNs30 ((o.polynomial_rings_iff_lem_218 M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem diff_eventually_lem_12 (K : CoreArithmeticNs812 D) {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs2220 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.matrixLinearDef_184.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem has_deriv_deriv_sum_eq_lem {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs2220 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.MatrixLinearNs2330 (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := diff_eventually_lem_12 K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((MatrixLinearNs826.Ab.complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (PolynomialRingsNs1928.core_arithmetic_prop_lem_8 r.1 (fun j => PolynomialRingsNs1928.mul r.1 ⟨matrix_linear_mem_lem_930 r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure ArtinGaloisNs2300 (a : SchemesCurvesNs4 m n) (P : MatrixLinearNs1610 a.A N n) (c : MatrixLinearNs44 μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.ConvexMeasureSitesNs2
  convex_measure_prop_lem_1812 : a.ConvexMeasureNs74 P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  polynomial_rings_eq_lem_3886 : ∀ x, a.ArtinGaloisNs846 x → c.MatrixLinearNs2330 (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem core_arithmetic_exists_lem_758 (mvpoly_poly_eq_lem_1152 : CoreArithmeticNs1416) (va : IsFinrankLogAbsExistsPred) (pt : IsPolynomialRingsExistsPred100) (hk : IsMatrixLinearExistsPred510) (abs_exists_lem_148 : IsMatrixLinearExistsPred478 μ o m ψ) {a a' : SchemesCurvesNs4 m n} {P P' c' 𝓔 h_matrix_hyp_56} (h : ArtinGaloisNs2300 (N := N) o ψ a P c 𝓔)
    (h' : ArtinGaloisNs2300 (N := N) o ψ a' P' c' h_matrix_hyp_56) (g : T.G) (π) (p : PolynomialRingsNs1260 g π) : ∃ e, P.ArtinGaloisNs82 a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : CoreArithmeticNs1920 N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        h_matrix_hyp_56.map (μ.val (o.pr (g • x))) * coeff_deg_sum_mem_lem (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := abs_exists_lem_148.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.toMatrixLinearNs1998 a'.toMatrixLinearNs1998 c c' _ _ P P' 𝓔 h_matrix_hyp_56 g π π' abs_exists_lem_148 h.ok h'.ok h.convex_measure_prop_lem_1812 h'.convex_measure_prop_lem_1812
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.polynomial_rings_eq_lem_3886 x (polynomial_rings_eq_lem_5652 a u)
  have r' := h'.polynomial_rings_eq_lem_3886 _ (polynomial_rings_eq_lem_5652 a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148
  rw [o.eqv] at r' t' ⊢
  have core_arithmetic_eq_lem_13686 := fun y {B : Subring T.F} {P : MatrixLinearNs1610 B N n} {c : MatrixLinearNs44 μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.MatrixLinearNs2330 y)
    (v : ∀ f : B, PolynomialRingsNs1928 μ y (ψ f) (ε f)) =>
    matrix_linear_mem_lem_2720 (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (coeff_le_lem_120 r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => surj_eq_lem_18 va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (matrix_det_eq_lem_236 g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (det_eq_lem_286 _ _).symm
  have s := (mvpoly_poly_eq_lem_1152 N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← matrix_iff_lem_80 c (pull c' (matrix_det_eq_lem_236 g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((det_mem_lem_36 c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (abs_exists_lem_148.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (MatrixLinearNs1360.mul r.1 (S := h_matrix_hyp_56.map π') (fun i k => have q := (pl _).1.2 (core_arithmetic_eq_lem_13686 _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (MatrixLinearNs1360.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨core_arithmetic_eq_lem_13686 _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem submoduleMatrixAbsDef {s : WittSubspaceNs8} (det_le_lem_16 : (matrix_linear_mem_lem_2370 s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : MatrixLinearNs1610 A s.N n} {ε : A →+* ℂ} {g : CoreArithmeticNs1920 s.N ℂ}
    (gi : ArtinGaloisNs1534 P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : IsPolynomialRingsEqPred490 s.N ℂ} {e : CoreArithmeticNs1920 s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, convexMeasureDef_642, l1⟩ := matrix_linear_eq_lem_12378
  let e₁ : CoreArithmeticNs1920 s.N AlgebraicNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = AlgebraicNumbers.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply AlgebraicNumbers.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [MatrixLinearNs1610.ad, cont_eq_lem_14, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((convexMeasureDef_642 _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← sum_eq_zero_lem_176 (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 s.L S).det = ((matrix_linear_mem_lem_2370 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 s.L ℤ)).symm
  exact (convexMeasureDef_642 _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (inj_eq_lem_48 (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ det_le_lem_16)))) this)) i)

theorem polynomial_rings_eq_lem_1046 : IsMatrixLinearEqPred1620 := fun c2 el mvpoly_poly_eq_lem_1152 core_arithmetic_eq_lem_10620 fs va combinatoricsGraphDef_88 pt polynomial_rings_mem_lem_312 ln mvpolyPolySuppDef_90 sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := polynomial_rings_mem_lem_312 D K
  obtain ⟨ψ, abs_exists_lem_148⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, matrixMatrixDef_114⟩ := sp D
  suffices ∀ x, ∃ a : CoreArithmeticNs228 o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, ArtinGaloisNs2300 o ψ a.toSchemesCurvesNs4 a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨polynomial_rings_mem_lem_228 _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, abs_exists_lem_148.cm, fun i j g π p => by
      simpa only [a3] using core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, matrixDef_332⟩ := ((va T).2.2 m s.m).1 (matrixMatrixDef_114.1.trans o.can.2.symm) x
  obtain ⟨c, hc, polynomial_rings_eq_lem_3886⟩ := abs_exists_lem_148.co _ a₀
  obtain ⟨L, h_step_hyp_3844, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, h_step_hyp_35608, hs, h_le_hyp_11512⟩ := mvpolyPolySuppDef_90 T D o m K μ ψ _ a₀ c x L abs_exists_lem_148 hc polynomial_rings_eq_lem_3886 matrixDef_332 hL s E₀ matrixMatrixDef_114
  obtain ⟨τ, h_le_hyp_8212⟩ := ta D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 T o m K μ ψ a₀ c x L P₀ 𝓔 abs_exists_lem_148 polynomial_rings_eq_lem_3886 matrixDef_332 hL h_step_hyp_35608 h_le_hyp_11512
  obtain ⟨S, hS⟩ := core_arithmetic_eq_lem_10620 _ _ L { P₀ with τ := τ } 𝒬 ⟨h_step_hyp_35608.1, h_step_hyp_35608.2, h_step_hyp_35608.3, h_step_hyp_35608.4, h_step_hyp_35608.5, h_step_hyp_35608.6, h_step_hyp_35608.7⟩
  obtain ⟨a, rfl, contDef_48, polynomial_rings_mem_lem_360⟩ := combinatoricsGraphDef_88 T m _ a₀ x (S.image Subtype.val) matrixDef_332 fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨scheme_eq_lem_284, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x contDef_48).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, polynomial_rings_mem_lem_360 _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : ArtinGaloisNs2300 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, polynomial_rings_eq_lem_3886,
    (combinatorics_graph_le_lem_2032 (φ := ψ.comp L.subtype) up ⟨h_le_hyp_11512.1, h_le_hyp_11512.2⟩ :)⟩
  have polynomial_rings_iff_lem_474 : CoreArithmeticNs1216 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_le_hyp_8212 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← matrix_linear_eq_lem_1518 (ψ.comp L.subtype), MvPolynomial.map_map, matrix_linear_eq_lem_1518]; rfl
  have f := fun x ε (h : a.ArtinGaloisNs1958 x ε) => fr D s l H ν 𝒬 E₀ sh matrixMatrixDef_114 K μ c a.A P _ 𝓔 _ ε ok dt.re (polynomial_rings_eq_lem_3886 x (polynomial_rings_eq_lem_5652 a h.1)) (artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 h)
  have iso : ∀ x ε, a.ArtinGaloisNs1958 x ε → ∃ g, MatrixLinearNs62 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 polynomial_rings_iff_lem_474).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.convex_measure_prop_lem_1812, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q polynomial_rings_iff_lem_474).1, fun γ p => ?_, fun complex_analytic_eq_lem_432 z hd => ?_⟩, fun x w u matrix_linear_iff_lem_906 polynomial_rings_lt_lem_158 => ?_⟩,
    contDef_48, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => contDef_48 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ matrix_eq_lem_2716 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← mvpoly_poly_eq_lem_1088, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (polynomial_rings_mem_lem_228 a γ p ▸ (T.matrix_linear_eq_lem_3452 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => core_arithmetic_eq_lem_25726 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.convex_measure_prop_lem_1812 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (mvpoly_poly_eq_lem_1152 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : CoreArithmeticNs1920 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, MatrixLinearNs1610.convex_measure_le_lem_46]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((abs_exists_lem_148.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (MatrixLinearNs1360.mvpoly_poly_eq_lem (polynomial_rings_ne_zero_lem_376 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (polynomial_rings_ne_zero_lem_376 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (polynomial_rings_exists_of_coprime_lem a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := matrix_eq_lem_28 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have tensorPower : ∀ Q : Polynomial ℚ, V * coeff_deg_sum_mem_lem (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show coeff_deg_sum_mem_lem _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine submoduleMatrixAbsDef (sh.submodule_eq_lem_354.1 ▸ sh.submodule_eq_lem_354.2.1.matrix_linear_mem_lem_2370) gi (fun f => complex_analytic_eq_lem_432 _ _ (tensor_liouville_eq_zero_lem_4 (h.2 f))) (fun i j => complex_analytic_eq_lem_432 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (matrix_linear_eq_of_ideal_lem (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← tensorPower, ← a3]
    exact congrArg (fun M : CoreArithmeticNs1920 D.n ℂ => g * (V * M)) (matrix_sum_eq_lem_132 (Rat.castHom ℂ) z).symm
  · have absDef_436 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := diff_eventually_lem_12 K matrix_linear_iff_lem_906 (Metric.mem_ball_self one_pos)
      polynomial_rings_lt_lem_158 ▸ ((MatrixLinearNs826.Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 (matrix_linear_iff_lem_906.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((cont_eq_lem_262 K o a.hu.1 _
      (polynomial_rings_ne_zero_lem_376 o x)).tendsto.comp absDef_436).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (matrix_linear_iff_lem_906.2.1 z p1)).1
    have r := e ▸ polynomial_rings_eq_lem_3886 _ (polynomial_rings_eq_lem_5652 a p2)
    have v := e ▸ artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 h
    have h_step_hyp_49314 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (artin_galois_eq_of_mvpoly_poly_lem_166 abs_exists_lem_148 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (matrix_linear_iff_lem_906.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((has_deriv_deriv_sum_eq_lem matrix_linear_iff_lem_906 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (has_deriv_deriv_sum_eq_lem matrix_linear_iff_lem_906 p1 r (h_step_hyp_49314 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (MatrixLinearNs1360.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_step_hyp_49314 i k, rfl⟩) i k).2)

end PureShimura.MatrixLinearNs2048.P
