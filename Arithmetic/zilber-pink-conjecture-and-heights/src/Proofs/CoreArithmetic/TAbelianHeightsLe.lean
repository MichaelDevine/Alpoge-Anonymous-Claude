import Proofs.CoreArithmetic.TCoreArithmeticEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.T
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs3984 K A MvPowerSeries Filter Topology
open PolynomialRingsNs1684 (PolynomialRingsNs232)

theorem IsAbelianHeightsLePred24 {R : Type} [CommRing R] (φ : R →+* PowerSeries ℂ) {a : R} (h : IsIntegral ℤ a) : φ a = .C (φ a).constantCoeff := by
  obtain ⟨r, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ a) (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible
    (h.map_of_comp_eq (Int.castRingHom ℂ) φ (RingHom.ext_int _ _))))
  rw [← e]; exact congrArg _ (PowerSeries.constantCoeff_C r).symm
theorem matrix_linear_eq_of_matrix_lem_218 {s : PolynomialRingsNs1658} {m : ℕ} {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] {t : Fin m → R} {B t' B'}
    {ψ : R →+* PowerSeries A} {Z} (G : ArtinGaloisNs636 s.H s.μ A) (τ : A →+* A') (ι : R' →+* R)
    (e : ∀ i, ι (t' i) = t i ∧ ∀ c, ι (B' i c) = B i c) (h : CoreArithmeticOneNs s t B ψ Z) :
    CoreArithmeticOneNs s t' B' ((PowerSeries.map τ).comp (ψ.comp ι)) (τ ∘ Z) := by
  obtain ⟨Y, a, b, c⟩ := h
  have d : ∀ f : PowerSeries A, (f.map τ).derivativeFun = f.derivativeFun.map τ := fun f => PowerSeries.ext fun i =>
    (PowerSeries.coeff_derivative _ i).trans ((congrArg τ (PowerSeries.coeff_derivative f i)).trans (by simp)).symm
  have b := IsCoreArithmeticEqPred1214 b (PowerSeries.map τ)
  have c := congrArg (Matrix.map · (PowerSeries.map τ)) c
  rw [Matrix.map_mul, (G.map PowerSeries.C).linear_recurrence_eq_lem_504] at b
  simp only [Matrix.map_mul, ← matrix_sum_eq_lem_132] at c
  refine ⟨Y.map (PowerSeries.map τ), (congrArg τ.mapMatrix a).trans (map_one _), ?_, (Matrix.ext fun _ _ => d _).trans (c.trans ?_)⟩
  · convert b using 3; funext i; simp
  · congr 2; funext i; simp [d, e]

section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {P U : ArtinGaloisNs1088 e} {Δ : ArtinGaloisNs88 Λ P} {ρ : ℝ}
  {ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : CoreArithmeticNs1920 e.s.N ℂ}
theorem ideal_prop_lem_88 (h3 : 3 < p) (o : Δ.ArtinGaloisNs2186 ρ U ev g) {t : e.w.V} (t0 : t ≠ 0) (abelianHeightsDef_260 : ∀ x, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (.C x) = e.ι x) (complexAnalyticDef_38 : ∀ i, t ∣ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (X i) - ev (X i)) :
    TensorLiouvilleNs16 (Ideal.span {t}) ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := fun G => by
  obtain ⟨π, c, -, d⟩ := IsMatrixLinearLePred76 (e := e.toLoc) p fun i => ev (X i)
  obtain ⟨k, hk⟩ := artin_galois_le_lem_16 (s := π) (c.elim (fun u => by rw [u]; exact (core_arithmetic_eq_lem_21396 h3).core_arithmetic_le_lem_36) fun ⟨i, u⟩ => by
    rw [u]; exact (o.2.2.1 i).trans_lt o.2.2.2.1) t0
  let q := Ideal.Quotient.mk (Ideal.span {t})
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun (MatrixLinearNs1352.inj_eq_of_mvpoly_poly_lem (f := q.comp ev) (g := q.comp matrix_linear_ne_zero_of_mvpoly_poly_lem_16) (I := (Ideal.span {π}).map q)
    (witt_subspace_le_lem_1314 (J := ⊥) (k := k) inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (hk.trans Ideal.mk_ker.ge)))
    (fun i => Ideal.mem_map_of_mem q (Ideal.mem_span_singleton.2 (d i))) (fun x => congrArg q ((o.2.1 x).trans (abelianHeightsDef_260 x).symm)) fun i =>
    (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (complexAnalyticDef_38 i))).symm) G).symm
theorem WittSubspaceNs580.on (E : WittSubspaceNs580 e) (N : cont_eq_lem_28 e.toLoc Δ.a (complex_analytic_eq_lem_4 Δ.c) Δ.F Δ.k⁻¹) (r1 : (p : ℝ)⁻¹ ≤ ρ) (o : Δ.ArtinGaloisNs2186 ρ U ev g) {Y Z}
    (y : SchemesCurvesNs588 e.H Δ.a (Ideal.span {(p : e.w.V)}) ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 Y) (t : ad e.H.L _ Z ^ 3 = 0) (fl : CoreArithmeticNs3732 e.H e.μ (ex e.H (-Z) * 1 * Y⁻¹)) :
    (∃ Q, MatrixLinearProductsNs U g (polynomial_rings_eq_lem_2610 e Z) Q) ∧ ∀ Q, MatrixLinearProductsNs U g (polynomial_rings_eq_lem_2610 e Z) Q → Δ.ArtinGaloisNs2186 ρ Q matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (g * IsNormLePred22 e Y⁻¹) := by
  obtain ⟨r, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := o
  have w := E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := ⟨Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Y', y', -⟩ := ((E.K ⊤).ty _ _ _ (IsAnalyticLtPred primeSpectrumIdealPrimeDef_4.1) _ _ _ (ev.comp Δ.F) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16.comp Δ.F) E.coreArithmeticDef_584 fun f => y.1 _).1
  have q := N _ _ _ _ _ Y Y' E.coreArithmeticDef_584 y.1 y y'
  rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)] at q
  replace q := congrArg (·⁻¹) q
  simp only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 _))] at q
  have ay := CoreArithmeticNs3984.T.polynomial_rings_eq_lem_90 E.v (E.K Λ) Δ.ok.1 ⟨p, core_arithmetic_eq_lem_21396 E.core_arithmetic_eq_lem_106, y⟩
  obtain ⟨_, mvpoly_poly_eq_zero_of_prime_val_lem, core_arithmetic_eq_lem_4108⟩ := E.G
  have gi := mul_mem matrix_linear_le_lem_1238 ((E.polynomial_rings_eq_lem_90 e.ι (E.polynomial_rings_eq_lem_90 e.ι (mvpoly_poly_eq_zero_of_prime_val_lem.sum_ne_zero_of_abs_lem (map_natCast e.ι _ ▸ core_arithmetic_eq_lem_4108.map e.ι) ay.1 ay.2)).2.1).2.2 e.w.V.subtype)
  have pf := abs_eq_lem_542 (x := e.ι) (x' := matrix_linear_ne_zero_of_mvpoly_poly_lem_16.comp MvPowerSeries.C) w.2.2.2.1 w.2.2.2.2.1.2 E.v fun x => by rw [← v1]; exact y.1 _
  rw [mul_one] at fl
  refine (E.mk' t (E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) matrix_linear_le_lem_1238).1.1.1 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 ev) (IsCoreArithmeticEqPred1214 Δ.iso.2.1 _) primeSpectrumIdealPrimeDef_4 y' (by
    rw [mul_assoc, q, ← mul_assoc]; exact matrix_linear_le_lem_816 fl (IsCoreArithmeticEqPred1214 Δ.iso.2.1 _))).imp_right fun m Q s =>
    ⟨matrix_linear_le_lem_1102 E.core_arithmetic_eq_lem_106 r s.1.1, DFunLike.congr_fun pf, fun j => ?_, v3, gi, ?_⟩
  · rw [← sub_add_cancel (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 _) (ev (X j))]
    exact (e.v.sum_le_lem_288 _ _).trans (max_le ((polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (Ideal.mem_span_singleton.1 (y.1 _))).trans (val_le_of_mvpoly_poly_lem.trans_le r1)) (v2 j))
  · have := m Q s
    rwa [q, map_mul, ← mul_assoc] at this

theorem core_arithmetic_prop_lem_3250 (artin_galois_eq_lem_4584 : IsMvpolyPolyFinrankExistsPred30) (polynomial_rings_eq_lem_7060 : IsMvpolyPolyDerivExistsPred) (s : Top.IsMvpolyPolyMvpolyExistsPred18 D) {M : ℕ} (L : PolynomialRingsNs1684.ConvexMeasureSitesNs p M) (coreArithmeticDef_584 : MatrixLinearNs1720 p e.w.V) {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {i}
    (matrix_linear_eq_lem_6810 : ∀ f ∈ D.IsNormAbsExistsPred8, AnalyticAt ℂ (fun ζ => f (w ζ)) 0) (IsCombinatoricsGraphLePred60 : ∀ᶠ ζ in 𝓝 0, w ζ ∈ D.X) (z0 : C.θ 3 (w 0) i ≠ 0)
    {ρ : _ → PowerSeries e.w.V} (sumDef_528 : ∀ j, CoeffStruct6 (fun ζ => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i (w ζ) j) ((ρ j).map e.w.V.subtype))
    {y : (PowerSeries e.w.V →ₐ[e.w.V] e.w.V) → _} (ideal_norm_ideal_iff_lem : ∀ ev, CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i (y ev) ∧ ∀ j, (ev (ρ j) : ℂ) = C.θ 3 (y ev) j / C.θ 3 (y ev) i)
    (val : ∀ n f, PolynomialRingsNs232 C e.v M n f → ∃ S : PowerSeries e.w.V, f (w 0) / C.θ 3 (w 0) i ^ n = S.constantCoeff ∧
      ∀ ev, f (y ev) / C.θ 3 (y ev) i ^ n = ev S) {n φ} (polynomial_rings_iff_lem_218 : PolynomialRingsNs232 C e.v M n φ) {S} (hS : ∀ ev, φ (y ev) / C.θ 3 (y ev) i ^ n = ev S) :
    CoeffStruct6 (fun ζ => φ (w ζ) / C.θ 3 (w ζ) i ^ n) (S.map e.w.V.subtype) := by
  have bs := (C.base 3 three_pos dvd_rfl).1
  have nz := IsCombinatoricsGraphLePred60.and ((matrix_linear_eq_lem_6810 _ (bs.artin_galois_prop_lem_1672 i)).continuousAt.eventually_ne z0)
  obtain ⟨κ, wt⟩ := bs.full
  have sum_exists_of_lin_indep_lem := (artin_galois_eq_lem_4584 D C p e.v κ M wt L.1 L.2.1).1
  obtain ⟨m, G, derivSumDef_2, hG⟩ := polynomial_rings_eq_lem_7060 D C κ M n φ i s wt L.1 L.2.1 ((sum_exists_of_lin_indep_lem n φ).1 polynomial_rings_iff_lem_218) _ IsCombinatoricsGraphLePred60.self_of_nhds z0
  have : ∀ b, ∃ T, CoeffStruct6 (fun ζ => G b (w ζ) / C.θ 3 (w ζ) i ^ (n + m)) T ∧
      (T, fun ev => G b (y ev) / C.θ 3 (y ev) i ^ (n + m)) ∈ IsAbsExistsPred92 e.w.V := fun b => by
    obtain ⟨polynomial_rings_iff_lem_218, R, r1, r2⟩ := hG b
    obtain ⟨β, matrix_linear_eq_lem_4104, h_step_hyp_38630⟩ := (sum_exists_of_lin_indep_lem _ _).2 polynomial_rings_iff_lem_218
    obtain ⟨T, h0, hT⟩ := val _ _ h_step_hyp_38630
    have q : ∀ {y} {v : ℂ}, (β • G b) y / C.θ 3 y i ^ (n + m) = v → β⁻¹ * v = G b y / C.θ 3 y i ^ (n + m) := fun v => by
      rw [← v, Pi.smul_apply, smul_eq_mul, mul_div_assoc, inv_mul_cancel_left₀ matrix_linear_eq_lem_4104]
    have mm := (IsAbsExistsPred92 _).smul_mem (abs_le_lem_1890 T) β⁻¹
    rw [Prod.smul_mk, show β⁻¹ • (fun ev => _) = _ from funext fun ev => q (hT ev)] at mm
    have artin_galois_iff_lem_86 := fun j => abs_le_lem_1890 (ρ j)
    simp only [(ideal_norm_ideal_iff_lem _).2] at artin_galois_iff_lem_86
    exact ⟨_, schemes_curves_prop_of_mvpoly_poly_lem_80 sumDef_528 ((matrix_linear_eq_lem_6810 _ polynomial_rings_iff_lem_218.1).div ((matrix_linear_eq_lem_6810 _ (bs.artin_galois_prop_lem_1672 _)).pow _) (pow_ne_zero _ z0)) (nz.mono fun ζ v => r1 _ v.1 v.2) r2
      (schemes_curves_eq_zero_lem_36 coreArithmeticDef_584 (rel _ (r := fun ev => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i (y ev)) artin_galois_iff_lem_86 mm R) fun ev => r1 _ (ideal_norm_ideal_iff_lem ev).1.1 (ideal_norm_ideal_iff_lem ev).1.2.1) (q h0), mm⟩
  choose T t1 t2 using this
  have q : ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → G true y / C.θ 3 y i ^ (n + m) - G false y / C.θ 3 y i ^ (n + m) = φ y / C.θ 3 y i ^ n :=
    fun y v z => by rw [← sub_div, ← derivSumDef_2 y v, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ z)]
  have z := sub_mem (sub_mem (t2 true) (t2 false)) (abs_le_lem_1890 S)
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at z
  rw [← sub_eq_zero.1 (schemes_curves_eq_zero_lem_36 coreArithmeticDef_584 z fun ev => sub_eq_zero.2 ((q _ (ideal_norm_ideal_iff_lem ev).1.1 (ideal_norm_ideal_iff_lem ev).1.2.1).trans (hS ev)))]
  exact schemes_curves_eq_lem_1228 (IsMatrixLinearEqPred1230.sub_mem (x := (T true, _)) (y := (T false, _)) (t1 true) (t1 false)) (nz.mono fun ζ v => q _ v.1 v.2)
end
variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsArtinGaloisExistsPred504)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red
theorem core_arithmetic_le_lem_4974 (lx : IsPolynomialRingsExistsPred156) (matrixDef_160 : IsCoreArithmeticEqZeroPred38) : IsPolynomialRingsExistsPred316 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealDef_134 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := matrixDef_160 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : WittSubspaceNs580 e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨o, core_arithmetic_eq_lem_4396, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨i, P₀, norm_sum_eq_lem_28, u⟩ := Δ.combinatoricsGraphDef_256
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : cont_eq_lem_28 e.toLoc Δ.a (complex_analytic_eq_lem_4 Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (IsAnalyticLtPred u.1) fun i =>
    h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ o _ _ _ _ ⊤ _ e.artinGaloisDef_1360 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (witt_subspace_eq_lem_834 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (core_arithmetic_eq_lem_4396 i).2, pc⟩ ⟨1, K.mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) _, (one_mul _).symm⟩ linear_recurrence_eq_lem_228
      (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) _ (supp_coeff_eq_lem_16 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun mvpoly_poly_le_of_submodule_lem => ?_, fun ρ U ev g v => ⟨⟨(E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 ev).1, IsCoreArithmeticEqPred1214 f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s mvpolyPolyIdealDef_138 m => ?_, fun B matrix_linear_ne_zero_of_mvpoly_poly_lem_16 constantZero abelianHeightsDef_260 complexAnalyticDef_38 => ?_⟩⟩⟩
  · have := schemes_curves_eq_lem_1018 (E.eq norm_sum_eq_lem_28 mvpoly_poly_le_of_submodule_lem ⟨mvpoly_poly_le_of_submodule_lem.1, _, _, _, (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 (e.ι.comp constantCoeff)).1, IsCoreArithmeticEqPred1214 f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, artin_galois_eq_of_prime_lem_52 norm_sum_eq_lem_28.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 e.K.subtype, matrix_linear_iff_lem_538 u this⟩
  · obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem s
    rw [pow_one] at mvpolyPolyIdealDef_138 m
    have t := artin_galois_eq_lem_8278 t p
    obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, Y, -, y, -, f'⟩ := absDef K o E.coreArithmeticDef_584 ev (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) (LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 fun i z => m i fun q => z (Subtype.ext q))) linear_recurrence_eq_lem_854)
      (matrix_det_dvd_lem witt_subspace_eq_lem_3268)
    exact ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, _, (E.on N r1 v y t f').2 Q mvpolyPolyIdealDef_138⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZero
  have pd := ideal_eq_of_prime_lem_32 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 pd (ideal_prop_lem_88 E.core_arithmetic_eq_lem_106 v (pow_ne_zero _ tensorLiouvilleDef_20) abelianHeightsDef_260 fun i => polynomial_rings_iff_of_mvpoly_poly_lem_2.2 ((complexAnalyticDef_38 i).trans (core_arithmetic_exists_lem_650 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.artinGaloisDef_1108 _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [witt_subspace_eq_lem_3268 i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.tac_step_4.det_eq_lem_342 z z z)
  have q := inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (artin_galois_eq_lem_8278 t _) (schemes_curves_eq_of_det_lem_2 (by rw [mul_one, q]; exact witt_subspace_eq_lem_3268) fl (det_eq_of_matrix_lem_126 (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), abs_sum_mem_lem_6 t, s, m Q s⟩

theorem core_arithmetic_eq_lem_42 (lx : IsPolynomialRingsExistsPred156) : IsMatrixLinearExistsPred190 := fun D C g s => (idealDef_134 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s).imp fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : IsArtinGaloisNeZeroPred6 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := schemes_curves_eq_lem_3174 (σ := Fin e.s.m) E.v
  have G := K.tac_step_4 _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.val_fld_2590.fn _ c u.1
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : IsPolynomialRingsEqPred490 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : AbelianHeightsNs112 e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [IsConvexMeasureExistsPred82, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.det_eq_lem_342 z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := absDef K (IsAnalyticLtPred u.1) (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 pa) (MvPowerSeries.C.comp x)
    (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 G (schemes_curves_eq_zero_lem_18 (artin_galois_eq_lem_8278 t p)) fun _ _ => trivial) (polynomial_rings_prop_lem_392 a MvPowerSeries.C)) (matrix_det_dvd_lem (IsCoreArithmeticEqPred1214 f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      CoreArithmeticNs3732 e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := IsCoreArithmeticEqPred1214 fl τ
    rw [Matrix.map_mul, Matrix.map_mul, sum_iff_lem_76 (det_eq_of_matrix_lem_126 ay), G.linear_recurrence_eq_lem_504, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨witt_subspace_eq_of_ideal_lem_12 τ y (ideal_le_lem_10 τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F mvpolyPolyIdealDef_138 r => ?_⟩
  · obtain ⟨sumDef_200, linear_recurrence_eq_lem_96⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [IsConvexMeasureExistsPred82, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem,
      one_mul, show j.map (RingHom.id _) = j from rfl] at linear_recurrence_eq_lem_96
    have a0 := polynomial_rings_prop_lem_392 ay constantCoeff
    have := matrix_linear_le_lem_816 (det_eq_lem linear_recurrence_eq_lem_96 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 a (linear_recurrence_eq_lem_872 a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 a0), nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 a)] at this
    have x0 := K.core_arithmetic_eq_lem_5498 (IsAnalyticLtPred u.1) E.coreArithmeticDef_584 sumDef_200.1 sumDef_200 this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v core_arithmetic_eq_lem_15176 using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : MatrixLinearNs380 constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.val_fld_2590.eta _ c u.1 i' f₀ co
    have d0 := polynomial_rings_eq_zero_of_inj_lem_4 (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← core_arithmetic_eq_lem_15176] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨core_arithmetic_le_lem_1694, f1⟩ := key L.polynomial_rings_exists_lem_14 (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 (schemes_curves_eq_lem_154 E.v)
    rw [show L.polynomial_rings_exists_lem_14.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at core_arithmetic_le_lem_1694
    rw [(K.ty _ _ _ (IsAnalyticLtPred u.1) _ _ _ _ _ pd core_arithmetic_le_lem_1694.1).1.unique core_arithmetic_le_lem_1694 (K.mvpoly_poly_eq_lem (IsAnalyticLtPred u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.artinGaloisDef_1108 _ _ _ (IsAnalyticLtPred u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 linear_recurrence_eq_lem_854 fun i j l => by
      rw [witt_subspace_eq_lem_3268 i j l]; exact dvd_zero _).unique (y₁ := -(L.polynomial_rings_exists_lem_14 ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 f _) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, one_mul]; exact witt_subspace_eq_lem_3268⟩
    refine funext fun k => (smul_eq_zero.1 ((core_arithmetic_eq_lem_15176 k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, IsConvexMeasureExistsPred82, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨core_arithmetic_le_lem_1694, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := core_arithmetic_exists_lem_144 E.core_arithmetic_eq_lem_106 dvd_rfl r ((E.mk' (artin_galois_eq_lem_8278 (by rw [matrix_eq_zero_lem_38, t, Matrix.map_zero _ (map_zero _)]) _) i a f u core_arithmetic_le_lem_1694 f1).2 Q (by
        convert mvpolyPolyIdealDef_138 using 1; funext i; simp [IsConvexMeasureExistsPred82, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩

theorem poly_eq_lem_2 : IsPolynomialRingsEqPred1170 := fun _ _ _ lx artin_galois_eq_lem_4584 polynomial_rings_eq_lem_7060 artin_galois_eq_lem_838 artin_galois_eq_lem_7156 core_arithmetic_eq_lem_14464 _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealDef_134 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_14464 g.toPolynomialRingsNs1658
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r matrix_linear_le_lem_2338 ln
  have E : WittSubspaceNs580 e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 core_arithmetic_eq_lem_14464 l c0
  have h3 := E.core_arithmetic_eq_lem_106
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, h_eq_hyp_7248, rfl⟩ := core_arithmetic_exists_lem_144 h3 L.2.1 r u₀
  obtain ⟨g, coreArithmeticDef_2634, ξ, F₀, matrix_linear_mem_lem_2394, hξ⟩ := e.tac_step_26.2.2.2.polynomial_rings_iff_lem_290 p combinatorics_graph_prop_lem_2 e.fix.1 e.w y (matrix_linear_eq_lem_3546 h_eq_hyp_7248)
  obtain ⟨c, polynomial_rings_eq_of_matrix_lem_166, ι, x, hx, ht, -, on⟩ := e.val_fld_2590.cont_mem_lem_26 g coreArithmeticDef_2634 (ξ.codRestrict e.w.V hξ) y F₀ matrix_linear_mem_lem_2394
  have o : c.ArtinGaloisNs2186 x y F₀ := (on _ _ _).2 (hx ▸ matrix_linear_mem_lem_2394)
  have lo := lx D _ _ _ (matrix_iff_lem_40 o)
  obtain ⟨q, -, rfl⟩ := core_arithmetic_eq_lem_3952 lx (matrix_iff_lem_40 o) (matrix_iff_lem_40 h_eq_hyp_7248)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => matrix_linear_exists_lem_586 polynomial_rings_eq_of_matrix_lem_166 v.2 (matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.val_mem_lem u u₀
  rw [v, mul_assoc, show j₀.map _ * IsNormLePred22 e j = _ from (map_mul (IsNormLePred22 e) _ _).symm] at r ln u
  replace a := linear_recurrence_eq_lem_954 (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := matrix_linear_le_lem_816 f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem matrix_linear_le_lem_2338
  have t' := schemes_curves_eq_zero_lem_66 (linear_recurrence_eq_lem_872 a) t
  replace ln : CoreArithmeticNs1946 e.toPolynomialRingsNs1658 F₀ (polynomial_rings_eq_lem_2610 e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(abs_sum_mem_lem_6 t').1, ln.2.mono fun ζ m => matrix_iff_lem_108.1 (by
    have := core_arithmetic_prop_lem_3518 lx (matrix_iff_lem_108.2 m) (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a) e.w.V.subtype).1 (IsCoreArithmeticEqPred1214 (det_eq_lem f (det_eq_of_matrix_lem_126 a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      schemes_curves_lt_lem_112 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a) _), mulVec_neg, mulVec_smul, linear_recurrence_eq_lem_50, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * IsNormLePred22 e j = _ from (map_mul (IsNormLePred22 e) _ _).symm, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, IsSubmoduleMatrixMatrixIffPred, h_bij_eq_hyp⟩ := h2 c.R (complex_analytic_eq_lem_4 c) x _ (IsAnalyticLtPred polynomial_rings_eq_of_matrix_lem_166) t'
  clear h2 u₀ h_eq_hyp_7248 v
  obtain ⟨ψ', a1, a2, h_step_hyp_49132, sumDef_528⟩ := artin_galois_eq_lem_7156 D C e.toPolynomialRingsNs1658 _ _ g ξ y F₀ _ w matrix_linear_mem_lem_2394 ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := artin_galois_eq_lem_838 D C e.toPolynomialRingsNs1658 _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (IsAbelianHeightsLePred24 _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (matrix_linear_eq_of_matrix_lem_218 E.tac_step_4 _ ι ht IsSubmoduleMatrixMatrixIffPred) h_step_hyp_49132
  have co : CoreArithmeticNs3762.SchemesCurvesNs6 c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.polynomial_rings_prop_of_mvpoly_poly_lem_412.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, MatrixLinearProductsNs P h ((ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, MatrixLinearProductsNs P h ((ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z)) Q → ∃ h', ArtinGaloisNs1958 Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := h_bij_eq_hyp ev
    rw [show (ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z) = polynomial_rings_eq_lem_2610 e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (artin_galois_eq_lem_8278 t _) i a f u y (schemes_curves_eq_of_det_lem_2 (by
      rwa [mul_assoc, schemes_curves_lt_lem_112 a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a), one_mulVec, ← mul_assoc, inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t _),
        one_mul]) f' (det_eq_of_matrix_lem_126 (CoreArithmeticNs3984.T.polynomial_rings_eq_lem_90 E.v (E.K ⊤) (IsAnalyticLtPred polynomial_rings_eq_of_matrix_lem_166) ⟨p, core_arithmetic_eq_lem_21396 h3, y⟩).1) (isUnit_det_of_left_inverse (inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.sumDef_340 (k := k) (n := n) (f := f) artin_galois_eq_lem_4584 (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => core_arithmetic_exists_lem_284 h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have ideal_norm_ideal_iff_lem := fun ev => (core_arithmetic_exists_lem_144 h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (polynomial_rings_eq_lem_2610 e _) ▸ ln.2.self_of_nhds)
  have matrix_linear_eq_lem_6810 : ∀ f ∈ D.IsNormAbsExistsPred8, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨S, hS⟩ := val n φ polynomial_rings_iff_lem_218
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, core_arithmetic_prop_lem_3250 artin_galois_eq_lem_4584 polynomial_rings_eq_lem_7060 s L E.v matrix_linear_eq_lem_6810 (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) sumDef_528 ideal_norm_ideal_iff_lem (fun n f polynomial_rings_iff_lem_218 =>
    (val n f polynomial_rings_iff_lem_218).imp fun T hT => ⟨(hT e0 P _ _ _ (matrix_linear_le_lem_1102 h3 (hQ e0).1.1 (schemes_curves_eq_lem_772 h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) polynomial_rings_iff_lem_218 fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩

end PureShimura.CoreArithmeticNs1968.T
