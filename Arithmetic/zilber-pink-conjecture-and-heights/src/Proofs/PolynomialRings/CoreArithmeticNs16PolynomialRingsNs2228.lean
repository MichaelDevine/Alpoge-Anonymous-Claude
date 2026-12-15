import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.MatrixLinear.MatrixLinearNs1220CoreArithmeticLe
import Proofs.MatrixLinear.CoreArithmeticNs1408FinrankSubmoduleMatrix
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs2868TensorLiouvilleExists
import Proofs.MatrixLinear.MatrixLinearNs1944MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs826 PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

structure PolynomialRingsNs2228 : Prop where
  cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred
  ch : PureShimura.N.PolynomialRingsMapsNs
  artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448
  artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432
  det_deriv_eq_lem_6 : IsBijIffPred
  val_le_lem_110 : IsLogHeightSeparableExistsPred
  it : IsDiffAnalyticSubmoduleNeZeroPred
  polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8
  primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70
  IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76
  pf : MatrixLinearNs1980
  polynomial_rings_prop_lem_664 : IsCardExistsPred114
  sp : IsMatrixLinearEventuallyPred32
  mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372
  poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546
  polynomial_rings_eq_lem_4406 : IsCompactNormIffPred
  IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64
  gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred
  mvpolyPolyIdealDef_138 : IsSubmoduleAbsExistsPred60
  li : SumStruct4
section
variable {κ : Type} {a b c : κ → ℂ}
theorem core_arithmetic_eq_lem_320 : ConvexMeasureNs1122 a b → ConvexMeasureNs1122 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem core_arithmetic_exists_lem_256 : ConvexMeasureNs1122 a b → ConvexMeasureNs1122 b c → ConvexMeasureNs1122 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem polynomial_rings_eq_lem_4668 {s : ℂ} (n : b ≠ 0) (e : b = s • a) : ConvexMeasureNs1122 a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem prod_ne_zero_lem_52 (σ : ℂ ≃+* ℂ) : ConvexMeasureNs1122 (σ ∘ a) (σ ∘ b) → ConvexMeasureNs1122 a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem polynomial_rings_eq_of_prod_lem {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : ConvexMeasureNs1122 a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine polynomial_rings_eq_lem_4668 (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem matrix_linear_exists_of_poly_lem {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) {k w r M : ℕ} {θ θ' : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ} {J f f' : IsMatrixDetPrimeExistsPred2 D}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {z z' : ℂ × IsPolynomialRingsEqPred490 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {s s' : ℂ} {d : CoreArithmeticNs3204 D} {g : CoreArithmeticNs1920 D.n ℝ}
variable (K k z f) in
def idealDerivDef_2 : IsMatrixDetPrimeExistsPred2 D := fun y => val_iff_lem_160 K.V z (K.hat k f) (1, K.cd y)
theorem polynomial_rings_eq_lem_2194 (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem tendsto_mem_lem_14 (e : f =ᶠ[𝓝[D.X] y] f') : idealDerivDef_2 K k f z =ᶠ[𝓝[D.X] y] idealDerivDef_2 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (ComplexAnalyticNs114.deriv_eq_lem_52 (matrix_linear_eq_lem_8764 K m.2 m.1 1)).eq_of_nhds
theorem artin_galois_prop_lem_2418 (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (tendsto_mem_lem_4 K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem tendsto_eq_lem_388 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def PolynomialRingsNs468 : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure PolynomialRingsNs2010 : Prop where
  m : x ∈ D.X
  j : IsMatrixLinearEventuallyPred26 D J x
  p : ∀ i, IsMatrixLinearEventuallyPred26 D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def PolynomialRingsNs8 (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def matrix_det_eq_lem : IsMatrixDetPrimeExistsPred2 D := fun y => J y ^ w * f (ψ y)
namespace PolynomialRingsNs2010
variable (l : PolynomialRingsNs2010 K k θ θ' ψ J x)
include l
theorem matrix_linear_eq_lem_6810 (s : ℂ) : AnalyticAt ℂ (PolynomialRingsNs8 K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((core_arithmetic_iff_lem_150 K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (core_arithmetic_iff_lem_150 K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : PolynomialRingsNs8 K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [PolynomialRingsNs8, (K.bij.2 x l.m).2.1]
theorem convex_measure_mem_lem_12 : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (matrix_det_eq_lem w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ PolynomialRingsNs8 K ψ J :=
  ((artin_galois_prop_lem_2418 l.m s).eventually l.e).mono fun p m => ((polynomial_rings_eq_lem_2194 m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem artin_galois_prop_lem_1672 (h : IsMatrixLinearEventuallyPred26 D f (ψ x)) : IsMatrixLinearEventuallyPred26 D (matrix_det_eq_lem w ψ J f) x :=
  core_arithmetic_mem_lem_896 K l.m one_ne_zero (((polynomial_rings_eq_lem_1150 K l.convex_measure_mem_lem_12 h _).comp_of_eq (l.matrix_linear_eq_lem_6810 1) (l.val 1)).congr (l.hat 1).symm)
theorem mvpolyPolyDef_720 (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] matrix_det_eq_lem k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem matrix_linear_eq_of_matrix_lem_4 : ConvexMeasureNs1122 (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, IsMatrixLinearEventuallyPred26 D (θ · i) (ψ x)) (i : PolynomialRingsNs468 K k θ' x 1) : Function.Injective (fderiv ℂ (PolynomialRingsNs8 K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((matrix_linear_eq_lem_8764 K l.m (l.mvpolyPolyDef_720 j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (polynomial_rings_eq_lem_1150 K l.convex_measure_mem_lem_12 (h j) _).differentiableAt)
      (l.matrix_linear_eq_lem_6810 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem val_lt_lem_294 (i : Function.Injective (fderiv ℂ (PolynomialRingsNs8 K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (PolynomialRingsNs8 K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.matrix_linear_eq_lem_6810 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.matrix_linear_eq_lem_6810.2 _ l.convex_measure_mem_lem_12)).eventually h
include H
theorem convexMeasureDef_2 : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((tendsto_mem_lem_4 K l.convex_measure_mem_lem_12).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem sum_ne_zero_of_abs_lem : ∀ᶠ y in 𝓝[D.X] x, PolynomialRingsNs2010 K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end PolynomialRingsNs2010
include H
def MatrixLinearNs1510 (p : ℂ × (Fin K.N → ℂ)) : (ℂ × IsPolynomialRingsEqPred490 D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.val_le_lem_110 D K).2.1 p).1
theorem polynomial_rings_mem_lem_340 (a : ℂ) : idealDerivDef_2 K k f (a • z + z') y = a * idealDerivDef_2 K k f z y + idealDerivDef_2 K k f z' y :=
  (congrArg _ (((MatrixLinearNs1510 H _).map_add _ _).trans (congrArg (· + _) ((MatrixLinearNs1510 H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem polynomial_rings_mem_lem_184 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) (s : ℂ) : val_iff_lem_160 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (idealDerivDef_2 K k f z) :=
  (core_arithmetic_eq_lem_13920 K hy h s z).trans (matrix_linear_eq_lem_8764 K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((core_arithmetic_eq_lem_13920 K m.2 m.1 1 z).eq_of_nhds.trans ((polynomial_rings_eq_lem_2194 m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem polynomial_rings_iff_lem_12 (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f y) : IsMatrixLinearEventuallyPred26 D (idealDerivDef_2 K k f z) y :=
  core_arithmetic_mem_lem_896 K hy one_ne_zero ((ComplexAnalyticNs114.cont_deriv_eq_lem_8 (core_arithmetic_eq_lem_13344 K) (polynomial_rings_eq_lem_1150 K hy h 1)).congr (polynomial_rings_mem_lem_184 H hy h 1))
theorem artinGaloisDef_1574 (j : K.J d k f f') : IsMatrixLinearEventuallyPred26 D f d.y ∧ IsMatrixLinearEventuallyPred26 D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem polynomial_rings_mem_lem_498 (j : K.J d k f f') : K.J d k (idealDerivDef_2 K k f z) (idealDerivDef_2 K k f' (d.τ z)) :=
  ComplexAnalyticNs114.ComplexAnalyticNs134.congr (ComplexAnalyticNs114.ComplexAnalyticNs134.val_iff_lem_160 (core_arithmetic_eq_lem_13344 K) j z) (polynomial_rings_mem_lem_184 H d.ok.1 (artinGaloisDef_1574 H j).1 1) (polynomial_rings_mem_lem_184 H d.ok.2.1 (artinGaloisDef_1574 H j).2.1 _)
theorem artin_galois_prop_lem_1672 (m : f ∈ D.IsNormAbsExistsPred8) (hx : x ∈ D.X) : IsMatrixLinearEventuallyPred26 D f x := (H.it D f).1.1 m.1 x hx
theorem polynomial_rings_mem_lem_490 (K : CoreArithmeticNs812 D) (a : CoreArithmeticNs1730 D g) (hx : x ∈ D.X) : diff_on_diff_eq_lem_22 D (g.map ofReal) k f x = idealIdealDef D g k f x :=
  congrArg (f · / _) (H.artinGaloisDef_132 D K _ (core_arithmetic_mem_lem_1164 a.1) x hx _ (core_arithmetic_eq_lem_1526 (a.2 x hx))).1
theorem polynomial_rings_eq_lem_4318 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) (h : IsMatrixLinearEventuallyPred26 D f (g *ᵥ y)) :
    idealDerivDef_2 K k (idealIdealDef D g k f) (0, ξ) y = idealIdealDef D g k (idealDerivDef_2 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((tendsto_mem_lem_14 (eventually_mem_nhdsWithin.mono fun _ => polynomial_rings_mem_lem_490 H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.artinGaloisDef_132 D K _ (core_arithmetic_mem_lem_1164 a.1) y hy _ (core_arithmetic_eq_lem_1526 (a.2 y hy))).2.2.2 k f h).2 ξ).trans (polynomial_rings_mem_lem_490 H K a hy))
theorem core_arithmetic_eq_of_matrix_lem_504 (d : CoreArithmeticNs3204 D) (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : ∃ m : CoreArithmeticNs3204 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, IsMatrixLinearEventuallyPred26 D f (g *ᵥ y) → K.J m k (idealIdealDef D g k f) f := by
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 _ (core_arithmetic_mem_lem_1164 a.1) _ hy _ (core_arithmetic_eq_lem_1526 (a.2 y hy))
  exact ⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, fun k f o => (((H.det_deriv_eq_lem_6 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_linear_le_lem_2088 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [matrix_linear_eq_lem_12402, one_pow, one_smul, matrix_linear_lt_lem_352, polynomial_rings_mem_lem_490 H K a hx]⟩⟩
theorem PolynomialRingsNs468.matrix_linear_eq_of_mvpoly_poly_lem_4 (i : PolynomialRingsNs468 K k θ y s) (hy : y ∈ D.X) (h : ∀ i, IsMatrixLinearEventuallyPred26 D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : PolynomialRingsNs468 K k θ y s' := fun u e => by
  have a := fun s j => (polynomial_rings_mem_lem_184 (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (polynomial_rings_eq_lem_2194 hy)
  simp only [val_iff_lem_160, diff_deriv_eq_zero_lem_2] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem core_arithmetic_ne_zero_lem_536 (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (B : ComplexAnalyticNs18 M k θ) (hy : y ∈ D.X) : PolynomialRingsNs468 K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.mvpolyPolyIdealDef_138 D K M k r θ M0 LinearRecurrenceNs110 B y hy).1 u (by
    rw [fderiv_pi fun i => (polynomial_rings_eq_lem_1150 K hy (artin_galois_prop_lem_1672 H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem PolynomialRingsNs468.val_lt_lem_128 (i : PolynomialRingsNs468 K k θ d.y 1) (j : K.CombinatoricsGraphNs80 d k θ θ') : PolynomialRingsNs468 K k θ' d.y' 1 := by
  refine PolynomialRingsNs468.matrix_linear_eq_of_mvpoly_poly_lem_4 H (fun u e => ?_) d.ok.2.1 (fun i => (artinGaloisDef_1574 H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := MatrixLinearNs1510 H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((ComplexAnalyticNs114.ComplexAnalyticNs134.val (ComplexAnalyticNs114.ComplexAnalyticNs134.val_iff_lem_160 (core_arithmetic_eq_lem_13344 K) (j l) _)).trans ((congrArg (val_iff_lem_160 K.V · _ _) t).trans (e l)))
    simpa [diff_deriv_eq_zero_lem_2, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem absDef {U : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, CoreArithmeticNs112 D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.poly_prop_of_coeff_lem_4 D y hy).2.2.2 U u
  ⟨_, b, (H.polynomial_rings_eq_lem_4406 D y hy ρ).1, Set.inter_self (matrixLinearDef_486 D y ρ) ▸ (H.poly_prop_of_coeff_lem_4 D y hy).2.2.1 y hy ρ, ((H.polynomial_rings_eq_lem_4406 D y hy ρ).2.1 a).1⟩
theorem IsSumPrimeExistsPred2 {k' r' a : ℕ} {val_fld_6330 : _ → Fin r' → ℂ} (B₀ : ComplexAnalyticNs18 (D := D) 3 k' val_fld_6330) (e : k = k' * a) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (B : ComplexAnalyticNs18 M k θ)
    (S : IsArtinGaloisExistsPred446 d.σ θ) (hx : x ∈ D.X) (p : ConvexMeasureNs1122 (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.CombinatoricsGraphNs80 d k θ θ' ∧ PolynomialRingsNs2010 K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.polynomial_rings_prop_lem_664 D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (MatrixLinearNs1220.artinGaloisDef_56 H.cn H.polynomialRingsDef_692 H.primeDef_258 M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.CombinatoricsGraphNs80 d (k' * a) θ fun y i => f i y := j
  have q := core_arithmetic_eq_lem_320 (core_arithmetic_exists_lem_256 (MatrixLinearNs1220.mvpoly_poly_eq_zero_lem_236 H.det_deriv_eq_lem_6 j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.mvpolyPolyIdealDef_138 D K M _ r θ M0 LinearRecurrenceNs110 B x hx).2.2 _ d.ok.2.1 _ (fun i => (artinGaloisDef_1574 H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := mvpoly_poly_eq_lem_2290 K d j (u.of_map d.σ.injective)
    refine (((artinGaloisDef_1574 H t).2.2 _).1 (MatrixLinearNs1220.matrix_linear_eq_lem_4650 H.det_deriv_eq_lem_6 (MatrixLinearNs1220.matrix_linear_eq_lem_10238 H.det_deriv_eq_lem_6 t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
