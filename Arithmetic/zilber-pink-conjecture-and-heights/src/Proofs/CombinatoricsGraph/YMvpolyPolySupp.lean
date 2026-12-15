import Proofs.ComplexAnalytic.YMvpolyPoly42
import Proofs.CoreArithmetic.PMatrixEq1374
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.Y
open Matrix Complex Filter Topology Metric
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_558 core_arithmetic_mem_lem_812)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℂ}

theorem mvpoly_poly_supp_eq_zero_lem_18 : D.co x x = 0 := by
  rw [PolynomialRingsNs280.co, show D.pm x *ᵥ mvpoly_poly_eq_lem_10 x = 0 from N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_154 (N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_986 _), mulVec_zero, smul_zero]
theorem core_arithmetic_eq_lem_1408 : D.e2 0 = 1 := by rw [PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]; simp
theorem det_norm_eq_lem_22 (g : CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 g x = D.detDef_26 (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.detDef_26, mvpoly_poly_supp_eq_zero_lem_18, core_arithmetic_eq_lem_1408, mul_one, mul_assoc _ g]
theorem combinatorics_graph_mem_lem_288 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → CoreArithmeticNs1920 D.n ℂ} (h : PolynomialRingsRingNs 𝓡 A) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    (fun p => D.detDef_26 (A p) x) ∈ 𝓡 := by
  have k := ((((PolynomialRingsRingNs.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).mul h).mul (PolynomialRingsRingNs.const (D.e2 (D.co D.y₀ x)))).mul (PolynomialRingsRingNs.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add
    (PolynomialRingsRingNs.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [PolynomialRingsNs280.detDef_26, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def IsCombinatoricsGraphExistsPred (x : IsPolynomialRingsEqPred490 D.n ℝ) (g : CoreArithmeticNs1920 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℝ := Classical.epsilon (IsTensorLiouvilleMemPred2 D g x)
theorem combinatorics_graph_eq_lem_30 (h : ∃ y, IsTensorLiouvilleMemPred2 D g x y) : IsTensorLiouvilleMemPred2 D g x (IsCombinatoricsGraphExistsPred x g) := Classical.epsilon_spec h
theorem combinatorics_graph_eq_lem_4376 (g : CoreArithmeticNs1920 D.n ℝ) (w : IsPolynomialRingsEqPred490 D.n ℝ) : g.map ofReal *ᵥ mvpoly_poly_eq_lem_10 w = mvpoly_poly_eq_lem_10 (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem combinatorics_graph_eq_lem_2154 {g : CoreArithmeticNs1920 D.n ℝ} (t : IsTensorLiouvilleMemPred2 D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [combinatorics_graph_eq_lem_4376, show mvpoly_poly_eq_lem_10 y - mvpoly_poly_eq_lem_10 (g *ᵥ x) = mvpoly_poly_eq_lem_10 (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.artinGaloisDef_152 y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, core_arithmetic_mem_lem_558 t.1, smul_mulVec, e, N.CoreArithmeticNs322.matrix_eq_lem_994, combinatorics_graph_eq_lem_4376] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg im (congrFun this i))
theorem matrix_eq_lem_2770 (R : Type) [CommRing R] (v : IsPolynomialRingsEqPred490 D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem witt_subspace_eq_of_mvpoly_poly_lem (a : D.MatrixLinearNs1498) (g : CoreArithmeticNs1920 D.n ℂ) (c : Fin a.m → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.detDef_26 (g * D.e2 (a.sumDef_266 (ζ • c))) x := by
  have k : MatrixLinearNs2564 (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (combinatorics_graph_mem_lem_288 ((PolynomialRingsRingNs.const g).mul (MatrixLinearNs2564.e2 (D := D) (k.artin_galois_eq_lem_88 fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem combinatorics_graph_eq_lem_4870 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
    (h : D.ComplexAnalyticNs154 f) {c : E → IsPolynomialRingsEqPred490 D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (diff_det_deriv_eq_lem h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
include artinGaloisDef_260
theorem card_exists_lem_116 (hx : x ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g x y) : IsCombinatoricsGraphExistsPred x g = y :=
  (((artinGaloisDef_260 D).2.2 x hx).2.2.2 g y a t).1 _ (combinatorics_graph_eq_lem_30 ⟨y, t⟩)
theorem core_arithmetic_eq_lem_9512 (hx : x ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g x y) {g' y'} (a' : MatrixLinearNs34 D g') :
    IsTensorLiouvilleMemPred2 D g' y y' ↔ IsTensorLiouvilleMemPred2 D (g' * g) x y' := (((artinGaloisDef_260 D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem polynomial_rings_eq_lem_5700 (IsNormAbsLtPred : N.IsAbsExistsPred366) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → CoreArithmeticNs1920 D.n ℂ} {p : E} (hx : x ∈ D.X)
    (matrix_linear_eq_lem_6810 : PolynomialRingsRingNs (coreArithmeticDef_1116 p) G) (ga : ∀ q, MatrixLinearNs34 D (G q)) (t : IsTensorLiouvilleMemPred2 D (G p) x y) : (∀ᶠ q in 𝓝 p, IsTensorLiouvilleMemPred2 D (G q) x (IsCombinatoricsGraphExistsPred x (G q))) ∧
      Tendsto (fun q => IsCombinatoricsGraphExistsPred x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (IsCombinatoricsGraphExistsPred x (G q))) p := by
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, -, h⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := PolynomialRingsRingNs.matrix_linear_eq_lem_6810 (A := fun q => (G q * (G p)⁻¹ : CoreArithmeticNs1920 D.n ℂ)) (matrix_linear_eq_lem_6810.mul (PolynomialRingsRingNs.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, IsCombinatoricsGraphExistsPred x (G q) ∈ O ∧ IsTensorLiouvilleMemPred2 D (G q) x (IsCombinatoricsGraphExistsPred x (G q)) ∧
      Φ (G q * (G p)⁻¹ : CoreArithmeticNs1920 D.n ℂ) = D.co D.y₀ (IsCombinatoricsGraphExistsPred x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := matrix_linear_eq_lem_2506 (ga q) (matrix_linear_eq_lem_110 (ga p) u)
    obtain ⟨y', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hq a2
    rw [core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at polynomial_rings_eq_lem_4406
    rw [card_exists_lem_116 artinGaloisDef_260 hx (ga q) polynomial_rings_eq_lem_4406]; exact ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (core_arithmetic_mem_of_det_lem.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.MatrixLinearNs1498)
theorem combinatorics_graph_eq_zero_lem_30 (z : Fin a.m → ℂ) : MatrixLinearNs34 D (D.e2 (a.sumDef_266 z)) := (artinGaloisDef_260 D).1 _ (by
  simp only [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, matrix_eq_lem_2770, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.polynomialRingsDef_124 _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem core_arithmetic_eq_zero_lem_140 {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.sumDef_266 z) * D.e2 (a.sumDef_266 z') = 1 := by
  rw [← (artinGaloisDef_260 D).2.1, h, show a.sumDef_266 0 = 0 by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266], core_arithmetic_eq_lem_1408]
theorem artinGaloisDef_1432 (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ IsAbsPropPred2 D γ = D.e2 (a.sumDef_266 fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → CoreArithmeticNs1920 D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.sumDef_266 fun j => 2 * M * n j) := fun n => by
    rw [show (a.sumDef_266 fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.mul_sum, mul_assoc], PolynomialRingsNs280.e2, L.matrix_linear_eq_zero_lem_1314, matrix_eq_lem_2770, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact core_arithmetic_eq_zero_lem_140 artinGaloisDef_260 a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : IsTensorLiouvilleMemPred2 D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact combinatorics_graph_eq_lem_2154 t' ▸ t.1
  have ia : IsMatrixLinearEqPred634 D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← matrix_eq_lem_2770, ← matrix_eq_lem_2770, e, (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.matrix_linear_eq_lem_8980 (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : IsDiffAbsExistsPred)
include cn
theorem norm_eq_lem_106 {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.SchemesCurvesNs116 (a.sumDef_266 z) x y) :
    matrixMatrixDef_4 D y * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ 2 = ‖D.detDef_26 (tensorKronecker D x * D.e2 (a.sumDef_266 (-star z + z))) x‖ := by
  have e : (D.e2 (a.sumDef_266 z)).map star = D.e2 (a.sumDef_266 (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.sumDef_266 z)) = ad D.L ℂ (a.sumDef_266 (star z)) := by
      ext i j; simp [ad, PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z) x hx y t).2.2, e, inv_eq_right_inv (core_arithmetic_eq_zero_lem_140 artinGaloisDef_260 a (add_neg_cancel _)), (artinGaloisDef_260 D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.SchemesCurvesNs116 (a.sumDef_266 z) x y) :
    matrixMatrixDef_4 D x ≤ matrixMatrixDef_4 D y * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := witt_subspace_eq_of_mvpoly_poly_lem a (tensorKronecker D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, matrix_linear_eq_lem_12938, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := c1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) x hx y t
    rw [hp, polynomial_rings_eq_lem_4406]
    refine mul_ne_zero (fun c => ?_) mvpoly_poly_eq_lem_1986
    by_cases e : x = y
    · subst e; exact (matrix_linear_eq_lem_12938 x hx).1.ne' (by rw [matrixMatrixDef_4, c, norm_zero])
    · exact (mul_pos (matrix_linear_eq_lem_12938 x hx).1 (matrix_linear_eq_lem_12938 y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.sumDef_266 0 = 0 by simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266], core_arithmetic_eq_lem_1408, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← norm_eq_lem_106 artinGaloisDef_260 a cn hx t] at this
omit artinGaloisDef_260 in
theorem norm_exists_lem_68 : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, matrix_linear_eq_lem_12938, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (matrix_linear_eq_lem_12938 _ mvpoly_poly_coeff_le_lem_62).2.2.2.2
  have k : MatrixLinearNs2564 (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, constantZero, hB⟩ := combinatorics_graph_mem_lem_288 ((MatrixLinearNs2564.e2 (D := D) (k.artin_galois_eq_lem_88 fun j i => (a.N j i : ℂ))).mul
    (MatrixLinearNs2564.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (matrix_linear_eq_lem_12938 _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, constantZero, fun z x hx => by rw [det_norm_eq_lem_22]; exact hB (z, ⟨x, hx⟩)⟩
theorem submodule_mem_lem_284 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → ‖f y / D.detDef_26 (D.e2 (a.sumDef_266 z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, matrix_linear_eq_lem_12938, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (matrix_linear_eq_lem_12938 _ mvpoly_poly_coeff_le_lem_62).2.2.2.2
  obtain ⟨B, b, constantZero, hB⟩ := norm_exists_lem_68 a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have MatrixLinearNs2180 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low artinGaloisDef_260 a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, core_arithmetic_le_lem_5742, -, core_arithmetic_le_lem_5916, -⟩ := matrix_linear_eq_lem_12938 x hx
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := matrix_linear_eq_lem_12938 y t.1
  have h3 : 1 ≤ T * matrixMatrixDef_4 D x := core_arithmetic_le_lem_5916.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have ideal_zmod_eventually_lem := norm_nonneg (D.detDef_26 (D.e2 (a.sumDef_266 z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ = j at h1 h2 ideal_zmod_eventually_lem
  have h4 : 1 ≤ T * (matrixMatrixDef_4 D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 MatrixLinearNs2180)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right MatrixLinearNs2180 core_arithmetic_le_lem_5742)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) MatrixLinearNs2180
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg MatrixLinearNs2180 (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have core_arithmetic_eq_lem_23628 : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left h_val_hyp_172 (mul_nonneg MatrixLinearNs2180 (sq_nonneg j))
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ideal_zmod_eventually_lem h2 2) (mul_nonneg MatrixLinearNs2180 C0)
    rw [mul_pow, ← pow_mul] at witt_subspace_eq_lem_2272
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) core_arithmetic_eq_lem_23628 e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end PureShimura.CombinatoricsGraphNs1064.Y
