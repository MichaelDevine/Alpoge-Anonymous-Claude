import Proofs.TensorLiouville.ALead
import Proofs.MatrixLinear.NContSubmoduleExp
import Proofs.CoreArithmetic.LCoreArithmeticIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.CoreArithmeticNs3758
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable (D : PolynomialRingsNs280)

scoped instance primeDef_224 : LieRing (IsPolynomialRingsEqPred490 D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (matrix_linear_eq_lem_7480 x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := matrix_linear_eq_zero_lem_986
  leibniz_lie := matrix_linear_eq_lem_128
scoped instance la : LieAlgebra ℝ (IsPolynomialRingsEqPred490 D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def abs_ne_zero_lem_140 : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def polynomial_rings_eq_lem_48 (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := (matrixDef_210 D.L y).mulVecLin
def wittSubspaceDef_836 (Z : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev CombinatoricsGraphNs324 : Prop := A.CombinatoricsGraphNs12 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D) (wittSubspaceDef_836 D) D.X (fun y _ e => ConvexMeasureNs1588 D y e) fun Y => D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y)
def rho (φ : ℝ →ₗ[ℚ] ℚ) : IsPolynomialRingsEqPred490 D.n ℝ →+ IsPolynomialRingsEqPred490 D.n ℝ := .mk' (fun x => matrix_linear_prop_of_prime_lem_26 (φ ∘ x)) fun x y => funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]
variable {D}
def artin_galois_le_lem_2234 (S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) : MatrixLinearNs1520 D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem matrix_linear_exists_of_submodule_lem_4 {S : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (h : A.PolynomialRingsNs748 (rho D) S) : matrixLinearDef_666 (artin_galois_le_lem_2234 S) = S :=
  le_antisymm (submodule_iff_lem_198.2 fun _ => id) fun x m => matrix_linear_iff_lem_1258.2 fun φ => h φ x m
theorem IsMvpolyPolyCoeffNeZeroPred : ∃ φ, A.ArtinGaloisNs2632 (rho D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (submodule_iff_lem_198 (U := artin_galois_le_lem_2234 S)).2 (fun _ => id) (matrix_linear_iff_lem_1258.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg matrix_linear_prop_of_prime_lem_26 (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show matrix_linear_prop_of_prime_lem_26 (φ ∘ (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (ψ ∘ u)) *ᵥ matrix_linear_prop_of_prime_lem_26 (φ ∘ x)
  rw [matrix_linear_eq_lem_6016, matrix_eq_lem_2154, matrix_iff_lem_134]

theorem ideal_eq_lem_78 (y u v : IsPolynomialRingsEqPred490 D.n ℝ) : A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) u v = u ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ v := by
  rw [PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem artin_galois_exists_of_prod_lem {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : A.SchemesCurvesNs156 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) where
  tr x z := (matrix_linear_eq_lem_12614 x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := coeff_abs_eq_zero_lem h
  lie := (matrix_linear_eq_lem_8440 h.1).matrix_linear_le_of_matrix_lem_2
  iso x z := by
    show (matrixDef_210 D.L y *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, matrix_linear_eq_lem_3284 h, mulVec_mulVec]
  pos x n := neg_pos.1 (((matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos n).trans_eq (ideal_eq_lem_78 y x x).symm)

theorem mvpoly_poly_eq_lem_416 (Z x : IsPolynomialRingsEqPred490 D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.artinGaloisDef_152 x) (D.artinGaloisDef_152 (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (core_arithmetic_mem_lem_320 Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem matrix_linear_iff_lem_826 {g : CoreArithmeticNs1920 D.n ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} (h : IsTensorLiouvilleMemPred2 D g x y) (Z : IsPolynomialRingsEqPred490 D.n ℝ) :
    IsTensorLiouvilleMemPred2 D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨cont_mem_lem_18 Z h.1, (core_arithmetic_iff_lem_386 (matrix_linear_mem_lem_2604 (cont_mem_lem_18 Z h.1))).2 (by
    rw [matrix_linear_eq_of_matrix_lem_1158, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (mvpoly_poly_eq_lem_416 Z y).eq, ← mulVec_mulVec, (core_arithmetic_iff_lem_386 (matrix_linear_mem_lem_2604 h.1)).1 h.2,
      mulVec_smul])⟩

theorem convexMeasureDef_606 (sp : InjStruct50) {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : A.MatrixLinearNs2362 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) y fun _ e => ConvexMeasureNs1588 D y e := by
  refine ⟨artin_galois_exists_of_prod_lem (matrix_linear_mem_lem_2604 h), matrix_eq_lem_2460, fun _ => matrix_linear_eq_zero_lem_332 (matrix_linear_mem_lem_2604 h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.polynomialRingsDef_124 i j).1, fun i j => (o.polynomialRingsDef_124 i j).2, o.IsCombinatoricsGraphLtPred14, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • matrix_linear_le_of_matrix_lem_2 D ℝ (e i) (mvpolyPolyDef_720 D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem polynomial_rings_eq_lem_5700 (Z Y x y : IsPolynomialRingsEqPred490 D.n ℝ) (h : D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x y) : D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (wittSubspaceDef_836 D Z Y)) (wittSubspaceDef_836 D Z x) (wittSubspaceDef_836 D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • mvpoly_poly_eq_lem_10 Y)) (ad D.L ℂ (I • mvpoly_poly_eq_lem_10 (wittSubspaceDef_836 D Z Y))) := by
    rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314]
    exact (mvpoly_poly_eq_lem_416 Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • mvpoly_poly_eq_lem_10 Y)) (D.e2 (I • mvpoly_poly_eq_lem_10 (wittSubspaceDef_836 D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := matrix_linear_iff_lem_826 (g := D.e2 (I • mvpoly_poly_eq_lem_10 Y)) h Z
  rw [s'.eq, IsTensorLiouvilleMemPred2, ← mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_1158 _ x] at this
  exact this

theorem matrixLinearDef_510 (sp : InjStruct50) (s2 : IsAbsSumExistsPred12) (tr : IsSumLtPred2) (ev : IsContSubmoduleExpEqZeroPred) (lt : LT) : CombinatoricsGraphNs324 D where
  convexMeasureDef_606 _ := convexMeasureDef_606 sp
  mvpolyPolyDef_720 y v := by
    show matrixDef_210 D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  polynomial_rings_le_lem_176 y h _ e t o := tr D _ e t y h o
  lie Z := (core_arithmetic_mem_lem_320 Z).matrix_linear_le_of_matrix_lem_2
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (core_arithmetic_mem_lem_320 Z).matrix_linear_mem_lem_2370 (core_arithmetic_eq_lem_19690 _)]
  mem Z _ := cont_mem_lem_18 Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, matrix_linear_eq_lem_11984, core_arithmetic_eq_lem_19690, one_mulVec]
  norm_le_of_matrix_abs_lem_2 _ := (ev.1 _ _).1
  artin_galois_eq_lem_4852 _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  polynomial_rings_eq_lem_5700 := polynomial_rings_eq_lem_5700
  cl := (closed_eq_lem_2 D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem zmodZmodDef (s2 : MatrixLinearNs2372.CoreArithmeticNs2740) (P : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (IsPolynomialRingsEqPred490 D.n ℝ))
    (χ : IsPolynomialRingsEqPred490 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (rho D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.PolynomialRingsNs6 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (IsPolynomialRingsEqPred490 D.n ℝ), (∀ x i, bs.repr x i = (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = artinGaloisDef_1108 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (matrix_linear_eq_lem_8980 P).1 (matrix_linear_eq_lem_8980 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.PolynomialRingsNs6 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : artinGaloisDef_1108 ℝ P⁻¹ = submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [mvpoly_poly_eq_lem_1986, e] at h ⊢
    refine (congrFun ((matrix_eq_lem_1592 _ _).trans (congrArg matrix_linear_prop_of_prime_lem_26 (matrix_iff_lem_134 φ _ x).symm)) i).trans ?_
    rw [matrix_linear_prop_of_prime_lem_26, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.CoreArithmeticNs2378 (abs_ne_zero_lem_140 D) (polynomial_rings_eq_lem_48 D y) (artinGaloisDef_1108 ℝ P *ᵥ a) v = a ⬝ᵥ ((artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 y * artinGaloisDef_1108 ℝ P) *ᵥ artinGaloisDef_1108 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [ideal_eq_lem_78, mulVec_mulVec, mul_assoc, (matrix_linear_eq_lem_8980 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have linear_recurrence_eq_lem_486 := fun v => k (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (artinGaloisDef_1108 ℝ P), (matrix_linear_eq_lem_8980 P).1, one_mulVec] at linear_recurrence_eq_lem_486
  simp only [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (linear_recurrence_eq_lem_486 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((linear_recurrence_eq_lem_486 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (artinGaloisDef_1108 ℝ P⁻¹), (matrix_linear_eq_lem_8980 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end PureShimura.N.CoreArithmeticNs3758
