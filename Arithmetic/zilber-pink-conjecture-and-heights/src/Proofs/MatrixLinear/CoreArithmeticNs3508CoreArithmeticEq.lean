import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq
import Proofs.CoreArithmetic.CoreArithmeticNs2178PolyEqMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1220CoreArithmeticLe
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs2068.CoreArithmeticNs3508
open Matrix Complex Filter Topology MatrixLinearNs636 MatrixLinearNs1556
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 schemesCurvesDef_654 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 polynomial_rings_mem_lem_578 core_arithmetic_mem_lem_812)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs1220 (matrix_linear_eq_lem_4650 matrix_linear_eq_lem_10238 mvpoly_poly_eq_zero_lem_236 core_arithmetic_exists_lem_526)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (Y : PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs2078 D)
def core_arithmetic_eq_lem_9548 (N : ℕ) (γ : matrixLinearDef_768 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) (i : Fin (Y.r N)) : ℂ := CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w N) (Y.η N · i) x
def SchemesCurvesNs116 (c : CoreArithmeticNs3204 D) (N : ℕ) (B : CoreArithmeticNs1920 (Y.r N) ℂ) (γ : matrixLinearDef_768 D.n) (A : CoreArithmeticNs1920 (Y.r N) ℂ) (β : matrixLinearDef_768 D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ core_arithmetic_eq_lem_9548 Y N γ x) i) fun x => (A *ᵥ core_arithmetic_eq_lem_9548 Y N β x) i
def PolynomialRingsNs756 (c : CoreArithmeticNs3204 D) (N : ℕ) (u : CoreArithmeticNs1920 D.n ℤ) (A : CoreArithmeticNs1920 (Y.r N) ℂ) (γ β : matrixLinearDef_768 D.n) : Prop :=
  matrixMatrixDef_106 (ZMod N) u * matrixMatrixDef_106 (ZMod N) γ.1 = matrixMatrixDef_106 (ZMod N) β.1 * matrixMatrixDef_106 (ZMod N) u ∧ SchemesCurvesNs116 K Y c N 1 γ A β
structure MatrixLinearNs2044 (ζ : ℂ) (c : CoreArithmeticNs3204 D) (u : ℕ → CoreArithmeticNs1920 D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  combinatoricsGraphDef_306 : K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3)
  one : MatrixLinearNs774 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N')
  wr : ∀ N, 0 < N → ArtinGaloisNs2734 (matrixMatrixDef_106 (ZMod N) (u N))
  abs_exists_lem_148 : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs756 K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs756 K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : matrixLinearDef_768 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {c d : CoreArithmeticNs3204 D} {A B A' B' : CoreArithmeticNs1920 (Y.r N) ℂ} {f g : IsMatrixDetPrimeExistsPred2 D} {ζ : ℂ}
  {u v : ℕ → CoreArithmeticNs1920 D.n ℤ} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (c2 : F.ArtinGaloisNs674) (MatrixLinearNs996 : 0 < N) (MatrixLinearNs1366 : 3 ∣ N)

include it in
theorem tac_step_26 (a : f ∈ D.IsNormAbsExistsPred8) (b : g ∈ D.IsNormAbsExistsPred8) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ MatrixLinearNs1220.polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include det_deriv_eq_lem_6 in
theorem SchemesCurvesNs116.mul (h : SchemesCurvesNs116 K Y c N B γ A β) (C : CoreArithmeticNs1920 (Y.r N) ℂ) : SchemesCurvesNs116 K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ core_arithmetic_eq_lem_9548 Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ core_arithmetic_eq_lem_9548 Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using matrix_linear_eq_lem_10238 det_deriv_eq_lem_6 (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include MatrixLinearNs996 MatrixLinearNs1366
theorem matrixDef {F : Fin (Y.r N) → IsMatrixDetPrimeExistsPred2 D} (h : ∀ i, D.ArtinGaloisNs1316 N (Y.w N) (F i)) : ∃ A : CoreArithmeticNs1920 (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include polynomialRingsDef_692 in
theorem polynomial_rings_iff_lem_218 (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (A : CoreArithmeticNs1920 (Y.r N) ℂ) (i) : D.ArtinGaloisNs1316 N (Y.w N) fun x => (A *ᵥ core_arithmetic_eq_lem_9548 Y N β x) i := by
  have := fun j => ((polynomialRingsDef_692 D).2.2 β _ _ (combinatorics_graph_le_lem_676 h)).2.1 N ((Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := CoreArithmeticNs3660 D) fun j (_ : j ∈ Finset.univ) => (CoreArithmeticNs3660 D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show core_arithmetic_eq_lem_9548 Y N β (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ Y.w N • core_arithmetic_eq_lem_9548 Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit MatrixLinearNs996 MatrixLinearNs1366 in
theorem matrix_linear_mem_lem_2682 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) : core_arithmetic_eq_lem_9548 Y N (β * γ) x = (D.detDef_26 (IsAbsPropPred2 D γ) x ^ Y.w N)⁻¹ • core_arithmetic_eq_lem_9548 Y N β (arithmeticAction γ x) :=
  funext fun _ => (Ab.matrix_eq_lem_2122 cn h hx).symm.trans (div_eq_inv_mul _ _)
omit MatrixLinearNs996 MatrixLinearNs1366 in
theorem matrix_linear_eq_lem_446 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) (i) :
    CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w N) (fun x => (A *ᵥ core_arithmetic_eq_lem_9548 Y N β x) i) x = (A *ᵥ core_arithmetic_eq_lem_9548 Y N (β * γ) x) i := by
  rw [matrix_linear_mem_lem_2682 cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem zmod_mem_lem_6 (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (hx : x ∈ D.X) : core_arithmetic_eq_lem_9548 Y N δ x = Y.η N x :=
  funext fun i => core_arithmetic_exists_lem_526 cn ((Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.2.2.1 i) h hx
theorem matrix_linear_mem_of_zmod_lem_8 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h' : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 (ZMod N) γ.1 = matrixMatrixDef_106 (ZMod N) β.1) (hx : x ∈ D.X) : core_arithmetic_eq_lem_9548 Y N γ x = core_arithmetic_eq_lem_9548 Y N β x :=
  funext fun i => MatrixLinearNs1220.matrix_linear_eq_lem_336 cn ((Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.2.2.1 i) h (artin_galois_le_lem_2804 (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem propIndicator (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : ∀ x ∈ D.X, A *ᵥ core_arithmetic_eq_lem_9548 Y N γ x = A' *ᵥ core_arithmetic_eq_lem_9548 Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.detDef_26 (IsAbsPropPred2 D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← matrix_linear_mem_lem_2682 cn (inv_mem h) x.2, mul_inv_cancel, zmod_mem_lem_6 cn MatrixLinearNs996 MatrixLinearNs1366 (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem sum_exists_lem_6 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h' : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ core_arithmetic_eq_lem_9548 Y N γ x = A *ᵥ core_arithmetic_eq_lem_9548 Y N β x) :
    matrixMatrixDef_106 (ZMod N) γ.1 = matrixMatrixDef_106 (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N MatrixLinearNs996 MatrixLinearNs1366).2.1
  have mvpolyPolyDef_950 := pow_ne_zero (Y.w N) (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 h) hx).1
  have core_arithmetic_eq_lem_9840 := pow_ne_zero (Y.w N) (schemesCurvesDef_654 cn (combinatorics_graph_le_lem_676 h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 h) hx) _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 h') hx)).1 ⟨_, div_ne_zero core_arithmetic_eq_lem_9840 mvpolyPolyDef_950, funext fun i =>
    ((div_eq_iff core_arithmetic_eq_lem_9840).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [core_arithmetic_eq_lem_9548, CombinatoricsGraphNs1064.idealIdealDef, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (ncard_supp_eq_zero_of_lin_indep_lem c2 (mul_mem (inv_mem h') (mul_mem (core_arithmetic_le_lem_6248 MatrixLinearNs1366 d1) h)) hx (by
    rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, ← d2, Ab.matrix_linear_eq_lem_4446])), Units.val_mul, map_mul, core_arithmetic_mem_lem_1012 d1, one_mul]
include det_deriv_eq_lem_6 it polynomialRingsDef_692
omit cn in
theorem SchemesCurvesNs116.core_arithmetic_mem_lem_6 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h' : γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : SchemesCurvesNs116 K Y c N B γ A β) (b : SchemesCurvesNs116 K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ core_arithmetic_eq_lem_9548 Y N γ x = B' *ᵥ core_arithmetic_eq_lem_9548 Y N γ' x := fun x m => funext fun i =>
  tac_step_26 it (polynomial_rings_iff_lem_218 polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h B i).1 (polynomial_rings_iff_lem_218 polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h' B' i).1 c.ok.1 ((Ab.core_arithmetic_iff_lem_472 K det_deriv_eq_lem_6 (a i)).1 (b i)) x m
omit cn in
theorem SchemesCurvesNs116.r (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h' : β' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : SchemesCurvesNs116 K Y c N B γ A β) (b : SchemesCurvesNs116 K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ core_arithmetic_eq_lem_9548 Y N β x = A' *ᵥ core_arithmetic_eq_lem_9548 Y N β' x := fun x m => funext fun i =>
  tac_step_26 it (polynomial_rings_iff_lem_218 polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h A i).1 (polynomial_rings_iff_lem_218 polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h' A' i).1 c.ok.2.1 ((CoreArithmeticNs2178.cont_eq_zero_lem det_deriv_eq_lem_6 (a i)).1 (b i)) x m
theorem SchemesCurvesNs116.det (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : SchemesCurvesNs116 K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul det_deriv_eq_lem_6 (of fun _ j => c.σ.symm (v j))
  have b' := a.mul det_deriv_eq_lem_6 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : CoreArithmeticNs1920 (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := propIndicator cn MatrixLinearNs996 MatrixLinearNs1366 h (b.core_arithmetic_mem_lem_6 det_deriv_eq_lem_6 it polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem SchemesCurvesNs116.matrix_linear_eq_lem_7476 (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : SchemesCurvesNs116 K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, SchemesCurvesNs116 K Y c N A γ 1 β → SchemesCurvesNs116 K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  have := SchemesCurvesNs116.det (c := d) cn det_deriv_eq_lem_6 it polynomialRingsDef_692 MatrixLinearNs996 MatrixLinearNs1366 h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul det_deriv_eq_lem_6 A⁻¹⟩
omit it polynomialRingsDef_692 in
theorem PolynomialRingsNs756.mvpoly_poly_eq_lem {u} (w : IsUnit (matrixMatrixDef_106 (ZMod N) u)) (h : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (a : PolynomialRingsNs756 K Y c N u A 1 β) : SchemesCurvesNs116 K Y c N 1 1 A 1 := fun i =>
  matrix_linear_eq_lem_4650 det_deriv_eq_lem_6 (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [matrix_linear_mem_of_zmod_lem_8 cn MatrixLinearNs996 MatrixLinearNs1366 h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit MatrixLinearNs996 MatrixLinearNs1366

theorem MatrixLinearNs2044.core_arithmetic_eq_lem_90 (h : MatrixLinearNs2044 K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ MatrixLinearNs2044 K Y ζ d v ∧
    ∀ N, 0 < N → matrixMatrixDef_106 (ZMod N) (v N) * matrixMatrixDef_106 (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ℕ → CoreArithmeticNs1920 D.n ℤ, ∀ N, matrixMatrixDef_106 (ZMod N) (v N) = (matrixMatrixDef_106 (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (matrixMatrixDef_106 (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → matrixMatrixDef_106 (ZMod N) (v N) * matrixMatrixDef_106 (ZMod N) (u N) = 1 := fun N a => by rw [core_arithmetic_eq_lem_15176, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.combinatoricsGraphDef_306 j), matrix_zmod_iff_lem_18.2 (by
    rw [core_arithmetic_eq_lem_15176, matrix_zmod_iff_lem_18.1 h.one, map_one, inv_one]), fun N N' a b => matrix_zmod_iff_lem_18.2 (by
      rw [core_arithmetic_eq_lem_15176, matrix_zmod_iff_lem_18.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((ideal_prime_eq_zero_lem b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => core_arithmetic_eq_lem_15176 N ▸ (h.wr N a).core_arithmetic_eq_lem_90, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, sqrtNormIntegralDef⟩ := h.abs_exists_lem_148 N a b
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ β, PolynomialRingsNs756 K Y c N (u N) A γ β → PolynomialRingsNs756 K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : SchemesCurvesNs116 K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(det_eq_lem_154 (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (matrixMatrixDef_106 (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.matrix_linear_eq_lem_7476 cn det_deriv_eq_lem_6 it polynomialRingsDef_692 a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (sqrtNormIntegralDef β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it polynomialRingsDef_692 in
theorem MatrixLinearNs2044.mul (h : MatrixLinearNs2044 K Y ζ c u) (h' : MatrixLinearNs2044 K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    MatrixLinearNs2044 K Y ζ b fun N => v N * u N := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, -, -, i⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, by rw [mvpoly_poly_eq_lem_1986, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.combinatoricsGraphDef_306 j) (h'.combinatoricsGraphDef_306 j), matrix_zmod_iff_lem_18.2 (by
    rw [map_mul, matrix_zmod_iff_lem_18.1 h.one, matrix_zmod_iff_lem_18.1 h'.one, ← map_mul, mul_one]), fun N N' a b => matrix_zmod_iff_lem_18.2 (by
      rw [map_mul, map_mul, matrix_zmod_iff_lem_18.1 (h.co N N' a b), matrix_zmod_iff_lem_18.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, sqrtNormIntegralDef⟩ := h.abs_exists_lem_148 N a n
  obtain ⟨A', m1, log_sum_prod_exists_lem⟩ := h'.abs_exists_lem_148 N a n
  have k : ∀ γ β δ, PolynomialRingsNs756 K Y c N (u N) A γ β → PolynomialRingsNs756 K Y d N (v N) A' β δ → PolynomialRingsNs756 K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul det_deriv_eq_lem_6 A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (log_sum_prod_exists_lem δ m).elim fun β s => (sqrtNormIntegralDef β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include artinGaloisDef_132 in
theorem mk_one (el : IsAbsExistsPred82) (c : CoreArithmeticNs3204 D) (h : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → MatrixLinearNs774 N (u N) δ.1) :
    ∃ d : CoreArithmeticNs3204 D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = arithmeticAction δ y ∧ MatrixLinearNs2044 K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, core_arithmetic_le_lem_3474⟩ := CoreArithmeticNs2178.mvpoly_poly_eq_lem (K := K) det_deriv_eq_lem_6 c (core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 h)).1 hy ((core_arithmetic_mem_lem_812 (combinatorics_graph_le_lem_676 h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.IsNormAbsExistsPred8, ∀ g, (∀ x ∈ D.X, g x = CombinatoricsGraphNs1064.idealIdealDef D δ w f x) → K.J d w g f := fun w f m g k =>
    core_arithmetic_le_lem_3474 w f ((it D f).1.1 m.1 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, diff_on_diff_eq_lem_22, Ab.core_arithmetic_iff_lem_176 K artinGaloisDef_132 h hx, CombinatoricsGraphNs1064.idealIdealDef])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (core_arithmetic_exists_lem_526 cn (b i) h m).symm,
    matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 (e 3 three_pos)).trans ((core_arithmetic_mem_lem_1012 h).trans (map_one _).symm)), fun N N' a b => matrix_zmod_iff_lem_18.2
      ((matrix_zmod_iff_lem_18.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (ideal_prime_eq_zero_lem b (matrix_zmod_iff_lem_18.1 (e N' a))).symm),
    fun N a => matrix_zmod_iff_lem_18.1 (e N a) ▸ det_eq_lem_322 el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := matrixDef a n (polynomial_rings_iff_lem_218 (Y := Y) polynomialRingsDef_692 a n (inv_mem h) 1)
  have k : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs756 K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [matrix_zmod_iff_lem_18.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (polynomial_rings_iff_lem_218 polynomialRingsDef_692 a n m A i).1 _ fun x hx => by
        have q := polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (mul_mem m h)) hx
        rw [matrix_linear_eq_lem_446 cn h hx, matrix_linear_mem_lem_2682 cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← zmod_mem_lem_6 cn a n (one_mem _) q, ← mulVec_smul,
          ← matrix_linear_mem_lem_2682 cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end PureShimura.MatrixLinearNs826.MatrixLinearNs2068.CoreArithmeticNs3508
