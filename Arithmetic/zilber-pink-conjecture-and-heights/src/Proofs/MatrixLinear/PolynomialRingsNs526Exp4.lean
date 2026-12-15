import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixDetNe
import Proofs.MatrixLinear.PolynomialRingsNs1846MatrixLinearNs98
import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762 Complex
open L (matrix_eq_lem_1910 matrix_linear_eq_lem_4996 sum_eq_zero_lem_176 matrix_linear_eq_zero_lem_1314 matrix_eq_lem_400 matrix_linear_eq_of_matrix_lem_1158 matrix_linear_mem_lem_940 matrix_linear_eq_lem_2948 matrix_eq_lem_1636 artin_galois_lt_lem_414 cont_mem_lem_18)
namespace PolynomialRingsNs1846
open scoped ComplexOrder in
theorem expDef_4 (D : PolynomialRingsNs280) : ∃ ε : CoreArithmeticNs1920 D.n ℂ, (∀ x, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.artinGaloisDef_152 y).mulVecLin ↔ ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_iff_of_submodule_lem_24 (matrix_linear_eq_lem_2948 (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.artinGaloisDef_152 y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((artin_galois_lt_lem_414 D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : CoreArithmeticNs1920 D.n ℝ) ofReal = -(matrix_linear_mem_lem_2370 D.L ℂ * (1 + (2 : ℂ) • D.artinGaloisDef_152 D.y₀ ^ 2)) by
      rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_linear_mem_lem_940]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => matrix_linear_eq_lem_9940 _ (fun x h => (m _).2 fun y t => ?_)
    (matrix_eq_lem_1636 a)⟩
  have k := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) x
  rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x = 0 from (m x).1 h y t, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at k
  rw [matrix_eq_lem_1910 a, mulVec_neg, mulVec_mulVec, PolynomialRingsNs280.artinGaloisDef_152, k, show ad D.L ℂ x * ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 y), show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from funext fun j => by
    simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite ofReal], matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, mulVec_neg, neg_eq_zero]
  exact matrix_linear_eq_zero_of_matrix_lem_62 _ _ y fun s => by
    rw [← matrix_linear_eq_zero_lem_1314, matrix_eq_lem_1910, neg_eq_zero]
    exact (m x).1 h _ (cont_mem_lem_18 _ t)
end PolynomialRingsNs1846
open PolynomialRingsNs1846
theorem IsTensorLiouvilleLtPred (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) : IsTotDegExistsPred8 := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : CoreArithmeticNs1920 D.n v.V →+* CoreArithmeticNs1920 D.n ℂ := v.V.subtype.mapMatrix
  have abelianHeightsDef_16 : ∀ A : CoreArithmeticNs1920 D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : CoreArithmeticNs1920 D.n ℚ), coeff_deg_sum_mem_lem ((e : ℚ) • A) = (e : ℂ) • coeff_deg_sum_mem_lem A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have integralDef_28 : ∀ (g : CoreArithmeticNs1920 D.n v.V) (z : IsPolynomialRingsEqPred490 D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.SchemesCurvesNs244 σ y y' u → ∃ g g' : CoreArithmeticNs1920 D.n v.V, MatrixLinearNs298 p g u ∧ f g * f g' = 1 ∧
      ∀ z : IsPolynomialRingsEqPred490 D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, submodule_eq_lem_196, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := matrix_eq_lem_3000 c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := matrix_eq_lem_3000 c q (C.wf _ _ _ _ submodule_eq_lem_196).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (matrix_eq_lem_1590 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, integralDef_28 g z⟩⟩
    have := integralDef_28 g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem β * f g := matrix_linear_eq_of_ideal_lem (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← abelianHeightsDef_16, ← abelianHeightsDef_16, ← map_mul, ← map_mul,
      (a₁.mul (matrix_eq_lem_1590 A)).eq c q ((matrix_eq_lem_1590 B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := expDef_4 D
  have cm : f g * ε = ε * f g := matrix_linear_mem_of_submodule_matrix_lem ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, IsConvexMeasureExistsPred82⟩ := den (ε.map φ)
    have IsConvexMeasureExistsPred82 : matrixMatrixDef_106 Z = (t : ℚ) • ε.map φ := Matrix.ext IsConvexMeasureExistsPred82
    refine matrix_linear_eq_of_ideal_lem (K := ℂ) t0 (show (t : ℂ) • (f g * coeff_deg_sum_mem_lem (ε.map φ)) = (t : ℂ) • (coeff_deg_sum_mem_lem (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← IsConvexMeasureExistsPred82, ← abelianHeightsDef_16, ← map_mul, ← map_mul, (a.mul (matrix_eq_lem_1590 Z)).eq c q ((matrix_eq_lem_1590 Z).mul a)
      (MatrixLinearSizeNs D C σ y y' u m Z fun s => matrix_eq_lem_362 ?_)]
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, IsConvexMeasureExistsPred82, smul_mul_assoc, mul_smul_comm, matrix_linear_eq_of_matrix_lem_802 φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end PureShimura.PolynomialRingsNs526
