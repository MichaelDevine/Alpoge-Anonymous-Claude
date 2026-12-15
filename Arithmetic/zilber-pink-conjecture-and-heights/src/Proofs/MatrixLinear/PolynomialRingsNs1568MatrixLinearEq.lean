import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs1206PolynomialRingsExists
import Proofs.ArtinGalois.MatrixLinearNs832EqPrime14
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs1568
open PureShimura Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 PolynomialRingsNs274
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PureShimura.MatrixLinearNs832.CoreArithmeticNs1206 hiding core_arithmetic_eq_lem_10130 prime_eq_lem_224 core_arithmetic_eq_of_prime_lem_18 matrix_linear_prop_of_prime_lem_28 core_arithmetic_eq_lem_14050 core_arithmetic_mem_lem_186 core_arithmetic_mem_lem_482 val_lt_lem_224 core_arithmetic_mem_lem_370 matrix_linear_exists_of_prime_lem_12
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 IsFinrankEqZeroPred matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334)
open Filter Topology

theorem matrix_linear_eq_of_mvpoly_poly_lem {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem core_arithmetic_lt_lem_330 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (matrixLinearDef_1292 : PolynomialRingsNs712 F) {R M r : ℕ} {D : PolynomialRingsNs280} {T T' : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {m' : T'.MatrixLinearNs1644} {x : T.X} {y : T'.X} {f : T.R}
include matrixLinearDef_1292
theorem matrix_linear_eq_lem_6694 (z : MatrixLinearNs14 m R) (h : CombinatoricsGraphNs270 m R x) (k : IsMultiplicativeSpectrumPoint m R f) : PolynomialRingsNs410 (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (polynomial_rings_prop_of_mvpoly_poly_lem_34 (σ := Empty) (by simp) z.2.1 (K.P.IsCoreArithmeticEqPred2 z.1) (fun i => mvpoly_poly_le_lem_318 (x := (⟨_, polynomial_rings_mem_lem_318 (h.polynomial_rings_exists_lem_10 i)⟩ : AlgebraicNumbers))
    (K.P.polynomial_rings_eq_of_coeff_lem_18 (algebraMap AlgebraicNumbers ℂ) (h.polynomial_rings_exists_lem_10 i))) p).2 0
  rw [core_arithmetic_lt_lem_330, MvPolynomial.coeff_zero_C] at this
  have e := K.P.coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact polynomial_rings_le_lem_1476 e ((mvpoly_poly_le_lem_174 z.1).trans matrixLinearDef_1292.polynomial_rings_le_lem_1280)
theorem matrix_linear_eq_lem_5282 (z : MatrixLinearNs14 m R) (h : CombinatoricsGraphNs270 m R x) (k : PolynomialRingsNs90 m R f) : PolynomialRingsNs410 (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : ContainsSpecialLinear (F R) := z.1.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R)
  refine polynomial_rings_le_lem_1476 (polynomial_rings_prop_of_mvpoly_poly_lem_120 (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.IsCoreArithmeticEqPred2 B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (matrixLinearDef_1292.polynomial_rings_eq_lem R)))
    (fun i => ?_) ?_) ((mvpoly_poly_le_lem_174 B).trans matrixLinearDef_1292.polynomial_rings_le_lem_1280)
  · rw [Polynomial.coeff_map]; exact matrix_linear_eq_lem_6694 matrixLinearDef_1292 z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem poly_coeff_eq_zero_lem_24 {s : ℂ} {b : ℕ} (h : PolynomialRingsNs410 R (s ^ b)) (matrix_linear_eq_lem_4104 : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : PolynomialRingsNs410 (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero matrix_linear_eq_lem_4104).2 a, (Polynomial.natDegree_expand ..).trans_le (matrixLinearDef_1292.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand matrix_linear_eq_lem_4104]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (matrixLinearDef_1292.polynomial_rings_eq_lem R))
  · simp
theorem matrix_linear_exists_lem_374 (L : MatrixLinearNs2280 T T') (z : MatrixLinearNs14 m' R) (ry : CombinatoricsGraphNs270 m' R y) (convexMeasureDef_866 : CombinatoricsGraphNs270 m R x) (artin_galois_le_lem_820 : CoreArithmeticNs428 m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), CombinatoricsGraphNs270 m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := ArtinGaloisStruct12 L ry.linear_recurrence_le_lem convexMeasureDef_866.linear_recurrence_le_lem h
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 z.1
  obtain ⟨i, n⟩ := prod_ne_zero_lem_6 m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← mvpoly_poly_ideal_mem_lem_26 L e]; exact (L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)).1 s y
  have u := matrixLinearDef_1292.combinatorics_graph_le_lem_2890 ((convexMeasureDef_866.polynomial_rings_exists_lem_10 i).up (R' := F (F R))) (matrix_linear_eq_lem_5282 matrixLinearDef_1292 z ry (artin_galois_le_lem_820.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .convexMeasureDef_16 fun j => schemes_curves_eq_lem_1672 s y j ▸ matrixLinearDef_1292.linear_recurrence_eq_lem_954 (poly_coeff_eq_zero_lem_24 matrixLinearDef_1292 u L.ev.1 (by omega) (by omega)) (ry.polynomial_rings_exists_lem_10 j).up, e, k⟩
theorem val_eq_lem_42 (z : ArtinGaloisNs2070 m R) (h : CombinatoricsGraphNs270 m R x) {c I} (n : T.ev x (complexAnalyticDef_2 m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (complexAnalyticDef_2 m c I)) = 1 := by
  simp only [complexAnalyticDef_2, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (matrixLinearDef_1292.polynomial_rings_eq_lem R).trans_lt t
  rw [val_le_lem_124 (h.polynomial_rings_exists_lem_10 _) n.2.1 p hp l V v, val_le_lem_124 (matrix_linear_eq_lem_6694 matrixLinearDef_1292 z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [val_le_lem_124 (h.polynomial_rings_exists_lem_10 i) ((m.core_arithmetic_ne_zero_lem_158 (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem matrix_linear_exists_of_prime_lem_18 (matrix_linear_eq_lem_6756 : IsCoprimeMemPred6 F S) (al : IsPrimeExistsPred136 F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    ComplexAnalyticNs18 (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, ArtinGaloisNs3002 D D (r ^ j) (o.mat η)) → CoreArithmeticNs2718 m v.V Δ := by
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (matrix_linear_eq_lem_6756 _ _ _ _ o m r z)) (core_arithmetic_mem_lem_370 matrixLinearDef_1292 r D.n hr.pos z.core_arithmetic_eq_lem_15082.2.2.2.2 le_rfl z.sd.1))
    (prime_eq_lem_224 (matrix_eq_lem_2064 al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem matrix_linear_prop_lem_80 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (IsNormAbsLtPred : N.IsAbsExistsPred366) (lv : PureShimura.F.CanonicalHeights) (tm : MatrixLinearNs832.ConvexMeasureNs1604.IsIdealExistsPred12) (schemes_curves_eq_lem_2736 : MatrixLinearNs832.IsIdealExistsPred8) (u0 : SchemesCurvesNs.IsArtinGaloisEqPred1428) (sub : SchemesCurvesNs.IsMatrixLinearEqPred912) (inj : SchemesCurvesNs.AbsStruct34)
    (matrix_linear_mem_lem_1216 : MatrixLinearNs832.IsArtinGaloisExistsPred192) (core_arithmetic_eq_lem_19024 : MatrixLinearNs832.IsValNeZeroPred4) (h_step_hyp_20346 : MatrixLinearNs832.IsMvpolyPolyExistsPred266) (schemes_curves_eq_lem_4032 : MatrixLinearNs832.IsArtinGaloisIffPred132) (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282) (matrix_linear_eq_lem_2624 : MatrixLinearNs832.IsCoprimeExistsPred16) (ext : MatrixLinearNs832.IsMatrixExistsPred210) (matrixDetMatrixDef_20 : CombinatoricsGraphNs484 F S) (core_arithmetic_exists_lem_408 : IsMatrixLinearEqPred664 F)
    (combinatorics_graph_eq_zero_of_mvpoly_poly_lem : IsPolySeparableInjExistsPred F) (cp : IsExpMonoSuppEventuallyPred F S) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266 F) (artin_galois_le_lem_1608 : DynamicalSetting F S) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2 F S) (finrank_det_le_of_submodule_matrix_lem : IsMatrixLinearExistsPred206 F) (polynomial_rings_eq_lem_4250 : IsMatrixLinearExistsPred152 F S) (matrix_linear_eq_lem_6756 : IsCoprimeMemPred6 F S)
    (al : IsPrimeExistsPred136 F S) (sumDef_528 : IsSumIffPred26 F) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) : IsMatrixLinearEqPred400 (IsCombinatoricsGraphLePred60 F) S := by
  intro D c 𝔱 M T o m R abs_lt_lem_418 submoduleDef_176
  classical
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 abs_lt_lem_418.1.1
  obtain ⟨M0, -, is, -⟩ := submoduleDef_176.core_arithmetic_eq_lem_15082
  refine core_arithmetic_eq_of_prime_lem_18 (matrix_linear_prop_of_prime_lem_28 (b := IsCombinatoricsGraphLePred60 F R) (P := fun (U : {U // IsFinrankEqZeroPred c 𝔱 U}) r _ => IsSubmoduleExistsPred92 r (IsCombinatoricsGraphLePred60 F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_step_hyp_8978, φ, z, l, b₁, h_mem_hyp_3732, sz⟩ := finrank_det_le_of_submodule_matrix_lem D c 𝔱 R abs_lt_lem_418 U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := matrixDetMatrixDef_20.absDef_436 rfl b₁.1 norm_abs_le_lem_8
  have h_eq_hyp_6804 := z₁.is
  obtain ⟨ρ, h_step_hyp_48976⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, artin_galois_le_lem_820, lb, lp, artin_galois_prop_lem_1672⟩ := polynomial_rings_eq_lem_4250 _ _ _ _ o m (F (F R)) submoduleDef_176.up _ _ _ _ o₁ m₁ _ z z₁ (combinatorics_graph_le_lem_3198 h_mem_hyp_3732) (matrix_le_lem_198 sz) l.mvpoly_poly_le_of_submodule_lem.1
  refine combinatorics_graph_eq_of_prime_abs_lem (artin_galois_le_lem_1608 _ _ ρ _ _ _ o₁ m₁ _ h_step_hyp_48976 z₁) fun r _ hr matrix_linear_le_of_matrix_lem_2 den x polynomialRingsDef_452 convexMeasureDef_866 I => ?_
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 (show ContainsSpecialLinear r from show 65536 ≤ r by omega)
  have c1 : c = submoduleMatrixMatrixDef_2 (φ.map Int.cast) *ᵥ D₁.y₀ + z := diff_matrix_exists_lem_2 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, polynomial_rings_eq_of_mvpoly_poly_lem_1356, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), CombinatoricsGraphNs270 m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (polynomial_rings_prop_lem_342 _ _ _ _ o₁ m₁ _ z₁).1 _ (matrix_linear_iff_lem_120 _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := matrix_linear_exists_lem_374 matrixLinearDef_1292 L (y := y) ms.1.up (.convexMeasureDef_16 fun i => by rw [e.finrankDef_12.1, (e.act y).2.2]; exact (r1.polynomial_rings_exists_lem_10 _).up) convexMeasureDef_866 artin_galois_le_lem_820.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, polynomial_rings_exists_lem_664, p1, polynomialRingsDef_452, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, polynomial_rings_exists_lem_664, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := core_arithmetic_exists_lem_998 (combinatorics_graph_eq_lem_4440 (core_arithmetic_exists_lem_408 T' m' _ ms)) (combinatorics_graph_eq_lem_4440 ry.IsConvexMeasureExistsPred2)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := c₀.2.1
  replace core_arithmetic_eq_lem_20322 : T'.ev y (complexAnalyticDef_2 m' u I₁) ≠ 0 := fun t => by simp [t] at core_arithmetic_eq_lem_20322
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (sumDef_528 T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ core_arithmetic_eq_lem_20322)) c₀.2.2 (artin_galois_le_lem_820.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c abs_lt_lem_418.2.1.1.1).1.trans polynomialRingsDef_452.symm)
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := absDef_16 L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, polynomial_rings_lt_lem_158, k, rfl⟩)
    · exact abelianHeightsDef_260
    obtain ⟨w₁, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := diff_mem_lem ch artinGaloisDef_260 IsNormAbsLtPred l a polynomial_rings_lt_lem_158 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans polynomial_rings_eq_of_mvpoly_poly_lem_1356.symm)
    refine complexAnalyticDef_38 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, matrix_linear_eq_lem_4104, h']))
      (congrArg _ polynomial_rings_lt_lem_158) (fun j f d => ?_) (fun i => diff_eq_lem_52 (matrix_linear_exists_lem_872 M0 is i) a.2.1 (diff_eq_lem_36 a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (polynomial_rings_eq_lem_4406 _ (artin_galois_prop_lem_1672 j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, polynomial_rings_exists_lem_664, e.x.apply_symm_apply, (o₁.sc _ (mvpoly_poly_eq_lem_1986 s u).1).1, (o.sc _ (a.2.1 s u)).1, diff_matrix_exists_lem_2, (mvpoly_poly_eq_lem_1986 s u).2])
  obtain ⟨A, abelianHeightsDef_64, coreArithmeticDef_1330, dA⟩ := core_arithmetic_eq_of_matrix_lem_476 T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => artin_galois_le_lem_820.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o₁ m₁ three_pos dvd_rfl h_eq_hyp_6804).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (prime_eq_lem_224 (polynomial_rings_prop_lem_342 _ _ _ _ o m _ submoduleDef_176).2)) (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r)
    (core_arithmetic_eq_lem_10130 (core_arithmetic_exists_lem_408 T₁ m₁ _ z₁.mvpoly_poly_eq_lem_12))) (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 (core_arithmetic_exists_lem_408 T' m' _ ms))))) (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 (prod_mem_of_submodule_lem_12 T' m' r ms.1.up T m L
    submoduleDef_176.mvpoly_poly_eq_lem_12.1.up artin_galois_le_lem_820.up))) (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 (cp _ _ ρ _ _ _ o₁ m₁ _ h_step_hyp_48976 z₁))) (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 convexMeasureDef_866.IsConvexMeasureExistsPred2)))))
    (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 ry.IsConvexMeasureExistsPred2)) (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (core_arithmetic_eq_lem_10130 (val_eq_lem_42 matrixLinearDef_1292 ms.up ry core_arithmetic_eq_lem_20322)))
      (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (combinatorics_graph_lt_lem_456 (F (F (F R))))))) (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (matrix_linear_exists_of_prime_lem_18 matrixLinearDef_1292 matrix_linear_eq_lem_6756 al submoduleDef_176.up hr))
      (core_arithmetic_eq_lem_14050 (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) (matrix_linear_exists_of_prime_lem_18 matrixLinearDef_1292 matrix_linear_eq_lem_6756 al z₁.up hr)) (prime_le_of_abs_lem (b := IsCombinatoricsGraphLePred60 F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, matrix_linear_le_of_matrix_lem_2, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, MvpolyPolyStruct20⟩, ⟨CoreArithmeticNs1462, wittMvpolyPolyDef_84, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have polynomial_rings_eq_lem_4404 : ∀ a i y I τ, IsMvpolyPolyPropPred34 m' v.V y I τ → PolynomialRingsNs1006 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (schemes_curves_eq_lem_2736 T' m' _ p G' A abelianHeightsDef_64.1 abelianHeightsDef_64.2.1 (tm T' m' _ p G' A ⟨abelianHeightsDef_64.1, abelianHeightsDef_64.2.1, abelianHeightsDef_64.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.val_exists_lem_148.2 ⟨coreArithmeticDef_1330 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.val_exists_lem_148.1 (b a _ (m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 _ i)))).2⟩)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := schemes_curves_eq_lem_4032 _ _ m₁ m' e _ p G₁ G'
  have mvpoly_poly_le_of_submodule_lem : ∀ y' ∈ D.submoduleAbsDef U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.ArtinGaloisNs1088 v.V y ∧ t.1 = L.s a y ∧ m.ArtinGaloisNs1088 v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := matrix_linear_exists_lem_198 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [polynomial_rings_exists_lem_664, lp, (e.act _).1, polynomial_rings_exists_lem_664, e.x.apply_symm_apply, (o₁.sc _ k').1, diff_matrix_exists_lem_2]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f mvpoly_poly_eq_lem_1986 f' polynomial_rings_eq_lem_4406 d d' h matrix_det_eq_lem_252 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := mvpoly_poly_le_of_submodule_lem y' k
    exact (matrix_linear_le_of_matrix_lem_2 _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : IsMvpolyPolyPropPred34 m' v.V y I₁ τ₁ := ⟨CoreArithmeticNs1462, ⟨u, u1, wittMvpolyPolyDef_84⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.PolynomialRingsNs64 j f → (∀ y I τ, IsMvpolyPolyPropPred34 m v.V y I τ → PolynomialRingsNs1006 v.V (τ f)) → (∀ a, IsInjEqZeroPred m' v.V (L.lam a f)) →
      (∀ y, m.ArtinGaloisNs1088 v.V y → o.pr y ∈ D.submoduleAbsDef U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, IsMvpolyPolyPropPred34 m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f mvpoly_poly_eq_lem_1986 d h matrixLinearDef_216 =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := mvpoly_poly_le_of_submodule_lem _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [val_eq_lem_268 d (witt_subspace_prop_lem_668 h3 P), ← mvpoly_poly_ideal_mem_lem_26 L h2]
      exact (core_arithmetic_eq_lem_19024 T' m' _ p G').1 _ (b a f mvpoly_poly_eq_lem_1986) (matrixLinearDef_216 a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 T' m' _ p G' y I₁ τ₁ c₁
      rw [← (h_step_hyp_20346 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (core_arithmetic_eq_lem_18812 L sub inj G q polynomial_rings_eq_lem_4404 d h a c₁)).2.1 (matrixLinearDef_216 a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (witt_subspace_exists_lem_2 L sub inj G b q polynomial_rings_eq_lem_4404 core_arithmetic_eq_lem_19024 G' (Δ' := CoreArithmeticNs782 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) MvpolyPolyStruct20
    ((linear_recurrence_eq_lem_228 Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => artin_galois_le_of_val_lem lv h_eq_hyp_6804 g₁ ((e.finrankDef_12.2.1 a).1 k)) CoreArithmeticNs1462 ((linear_recurrence_eq_lem_228 Δ₁).2 y (den Δ₁ _ g₁ polynomial_rings_eq_of_mvpoly_poly_lem_1356 ((f1 y).1 CoreArithmeticNs1462)))
    (f2 cp) ry.linear_recurrence_le_lem (IsArtinGaloisLtPred2 (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 d d' h matrix_det_eq_lem_252).elim (fun n => ⟨f, .inl rfl, fn j f mvpoly_poly_eq_lem_1986 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' polynomial_rings_eq_lem_4406 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, polynomial_rings_exists_lem_664, (e.act _).2.1, o.eqv, o₁.eqv, polynomialRingsDef_452, polynomial_rings_eq_of_mvpoly_poly_lem_1356, c1]
    show submoduleMatrixMatrixDef_2 _ *ᵥ _ = _ *ᵥ submoduleMatrixMatrixDef_2 (μ η') *ᵥ _ + _
    rw [mulVec_add, core_arithmetic_eq_of_val_lem_12 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura.L.matrix_eq_lem_2850, ← PureShimura.L.matrix_eq_lem_2850, w]

theorem matrix_linear_prop_lem_1092 (h_step_hyp_28488 : SchemesCurvesNs.IsFinrankEqPred26) (h_step_hyp_33620 : SchemesCurvesNs.AbsStruct34) (h_step_hyp_57848 : MatrixLinearNs832.IsCoeffValLtPred) (h_step_hyp_21180 : MatrixLinearNs832.matrixMatrixDef_282) (h_step_hyp_54570 : MatrixLinearNs832.IsCoprimeExistsPred16) (h_step_hyp_32422 : MatrixLinearNs832.IsSubmoduleNeZeroPred2) (polynomial_rings_prop_lem_342 : IsMvpolyPolyValIffPred2 F S) (matrix_linear_eq_lem_6756 : IsCoprimeMemPred6 F S)
    (al : IsPrimeExistsPred136 F S) (matrix_linear_eq_lem_8890 : IsMatrixLinearEqPred400 F S) : IsMatrixLinearEqPred458 (IsCombinatoricsGraphLePred60 F) S := by
  intro D c 𝔱 M T o m R abs_lt_lem_418 submoduleDef_176
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 abs_lt_lem_418.1.1
  have := submoduleDef_176.mvpoly_poly_eq_lem_12.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := submoduleDef_176.core_arithmetic_eq_lem_15082
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_step_hyp_28488 T).1
  have h_step_hyp_39844 := (h_step_hyp_21180 D c 𝔱 abs_lt_lem_418.2.1).1
  obtain ⟨x₀, h_cont_hyp_186, hx₀⟩ := (polynomial_rings_prop_lem_342 _ _ _ _ o m _ submoduleDef_176).1 c h_step_hyp_39844 abs_lt_lem_418.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c h_step_hyp_39844.1).1.trans h_cont_hyp_186.symm)
  refine combinatorics_graph_eq_of_prime_abs_lem (matrix_linear_eq_lem_8890 D c 𝔱 M T o m R abs_lt_lem_418 submoduleDef_176) fun r _ hr matrix_linear_le_of_matrix_lem_2 hLr => ?_
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 (show ContainsSpecialLinear r from show 65536 ≤ r by omega)
  choose W _ h_step_hyp_33770 h_nat_deg_eq_hyp h_step_hyp_41480 using fun q : artinGaloisDef_772 c 𝔱 × MatrixLinearNs1568 m => hLr q.1.1 q.1.2 x₀ h_cont_hyp_186 hx₀.up q.2
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_linear_prop_of_prime_lem_28 h_step_hyp_41480) (matrix_linear_exists_of_prime_lem_18 matrixLinearDef_1292 matrix_linear_eq_lem_6756 al submoduleDef_176.up hr)) (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (polynomial_rings_prop_lem_342 _ _ _ _ o m _ submoduleDef_176).2) (core_arithmetic_eq_lem_10130 hx₀.IsConvexMeasureExistsPred2))
    (combinatorics_graph_lt_lem_456 (F (F r))))) fun p v hp ⟨⟨h1, h_eq_hyp_9622⟩, ⟨⟨h_eq_hyp_7670, _⟩, h5⟩, core_arithmetic_eq_lem_23628⟩ Δ x hΔ hxc h_step_hyp_25566 => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (h_cont_hyp_186.trans hxc.symm)
  have artin_galois_eq_lem_9628 : v.V.valuation s.1 = 1 := val_eq_lem_460 m v.V x₀ s h5 (hs ▸ h_step_hyp_25566)
  rw [hs]
  refine artin_galois_prop_of_val_lem_28 m v.V Δ x₀ s artin_galois_eq_lem_9628 ?_
  obtain ⟨I, τ, h_step_hyp_57228⟩ := (h_step_hyp_33620 T m v.V p h_eq_hyp_7670 x₀).1 h5
  apply h_step_hyp_57848 T m v.V p h_eq_hyp_7670 Δ x₀ I τ (h_eq_hyp_9622 Δ fun η k => ((hΔ η).1 k).1) h_step_hyp_57228
  intro j f hfB h_nat_deg_hyp_6 hfI h_cont_hyp_40 b
  obtain ⟨c', hc', h_step_hyp_17514⟩ := h_step_hyp_57228.2.1
  have h_step_hyp_11710 : T.ev x₀ (complexAnalyticDef_2 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_hyp_17514; exact zero_ne_one h_step_hyp_17514
  have coeff_ne_zero_of_val_lem : T.ev (o.sec c) (complexAnalyticDef_2 m c' I) ≠ 0 :=
    artin_galois_ne_zero_lem_564 (deg_prop_lem_4 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_step_hyp_11710)
  have mvpoly_poly_submodule_exists_lem_6 := h_step_hyp_32422 D (S.C D) M T o m hM h3 hIs c 𝔱 abs_lt_lem_418.2.1 c' hc' I coeff_ne_zero_of_val_lem
  have h_step_hyp_37802 : Submodule.span ℂ (⋃ u : artinGaloisDef_772 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← mvpoly_poly_submodule_exists_lem_6, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : artinGaloisDef_772 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (h_nat_deg_eq_hyp (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := matrix_linear_eq_of_mvpoly_poly_lem h_step_hyp_37802
  refine val_lt_of_sum_lem_4 v.V _ (E b) g (fun i => matrix_linear_mem_lem_436 (matrixLinearDef_1292.cont_measurable_matrix_eq_lem (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => h_step_hyp_33770 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp core_arithmetic_eq_lem_23628 _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_step_hyp_61374, Δ', -, h_step_hyp_55418⟩ := (h_step_hyp_54570 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_mem_hyp_1406 : PolynomialRingsNs2168 v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have val_fld_128 : η ∈ Δ := (hΔ η).2 ((h_step_hyp_55418 η).1 hη).1
    have := h_cont_hyp_40 η val_fld_128 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨matrixLinearDef_936, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j h_step_hyp_55418 f hfB f hfB h_nat_deg_hyp_6 h_nat_deg_hyp_6
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_mem_hyp_1406
  have h_step_hyp_3108 : matrixLinearDef_936 = f := by simpa using hg0
  subst h_step_hyp_3108
  exact hW τ h_step_hyp_57228 (g i) hu


end PureShimuraBounds.M.PolynomialRingsNs1568
