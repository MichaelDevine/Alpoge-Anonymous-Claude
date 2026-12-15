import Proofs.MatrixLinear.PolynomialRingsNs606MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart3
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs1886
open Matrix

theorem matrix_linear_eq_of_submodule_lem_42 (ad : CoreArithmeticNs2568.IsCoprimeNormIffPred) : IsMatrixLinearMemPred42 := fun D _ β m ω c =>
  ((CoreArithmeticNs2568.MatrixLinearNs1282.submodule_iff_lem_66.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : CoreArithmeticNs3740.ArtinGaloisNs3102) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) : IsMatrixLinearExistsPred220 := by
  intro D y₁ m
  have e := matrix_linear_mem_lem_1224 D y₁ m
  obtain ⟨-, -, -, h, j, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := tr (matrixLinearDef_1108 D y₁ m) D (1 : CoreArithmeticNs1920 D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : IsPolynomialRingsEqPred490 D.n ℝ => show (1 : CoreArithmeticNs1920 D.n ℝ) * PureShimura.ad D.L ℝ x = PureShimura.ad D.L ℝ ((1 : CoreArithmeticNs1920 D.n ℝ) *ᵥ x) * (1 : CoreArithmeticNs1920 D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (polynomialRingsDef_692 (matrixLinearDef_1108 D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (matrixLinearDef_1108 D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (core_arithmetic_eq_lem_9840 y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 mvpolyPolyDef_950) k) ((M f).2
    ⟨(show (fun x => f ((1 : CoreArithmeticNs1920 D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : matrixLinearDef_768 D.n) g (y : IsPolynomialRingsEqPred490 D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have prop_fld_1064 (h : CoreArithmeticNs1920 D.n ℝ) (r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D h) (G : CoreArithmeticNs1920 D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.detDef_26 G y * j y = j (h *ᵥ y) * (matrixLinearDef_1108 D y₁ m).detDef_26 G y := by
    subst s
    exact (congrArg (fun x => CoreArithmeticNs3740.IsCardProdExistsPred12 D h x * j y) (one_mulVec y)).symm.trans
      ((prop_fld_68 h h (show h * (1 : CoreArithmeticNs1920 D.n ℝ) = (1 : CoreArithmeticNs1920 D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (prop_fld_1064 _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (arithmeticAction γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem val_lt_of_mvpoly_poly_lem_10 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (ad : CoreArithmeticNs2568.IsCoprimeNormIffPred) (tr : CoreArithmeticNs3740.ArtinGaloisNs3102) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (polynomialRingsDef_692 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (lv : F.CanonicalHeights) : IsMatrixLinearExistsPred202 :=
  matrix_linear_mem_lem_2704 hc co (move tr cn polynomialRingsDef_692 lv) (matrix_linear_eq_lem_11632 hc co (matrix_linear_eq_of_submodule_lem_42 ad))
end PureShimura.PolynomialRingsNs606.CoreArithmeticNs1886
