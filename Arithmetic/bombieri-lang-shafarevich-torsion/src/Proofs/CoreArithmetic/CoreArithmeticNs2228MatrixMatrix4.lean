import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs2228MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2228
open Matrix
open MatrixLinearNs2372 (artinGaloisDef_1040)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem matrixMatrixDef_4 {I : Type} [Fintype I] {f : I → Matrix α (artinGaloisDef_1040 h) ℚ} {S : Matrix (artinGaloisDef_1040 g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} (s : W ∈ MatrixLinearNs2372.absDef_314 h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (artinGaloisDef_1040 h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : artinGaloisDef_1040 h → ℚ,
      (P *ᵥ fun i => ((IsAbsPropPred2 ℚ f *ᵥ x) i : ℂ)) = N *ᵥ MatrixLinearNs2372.matrixDef_792 W *ᵥ fun i => ((D • x) i : ℂ)) :
    IsAbsPropPred2 ℝ f * -MatrixLinearNs2372.artinGaloisDef_132 W = j * IsAbsPropPred2 ℝ f := by
  have a : P * IsAbsPropPred2 ℂ f = (D : ℂ) • (N * MatrixLinearNs2372.matrixDef_792 W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : artinGaloisDef_1040 h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (IsAbsPropPred2 ℝ f).map Complex.ofReal = IsAbsPropPred2 ℂ f := by ext; simp
  have b : P * (IsAbsPropPred2 ℝ f * -MatrixLinearNs2372.artinGaloisDef_132 W).map Complex.ofReal = P * (j * IsAbsPropPred2 ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      core_arithmetic_eq_lem_22880 s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (IsAbsPropPred2 ℝ f * -MatrixLinearNs2372.artinGaloisDef_132 W) p q) (a₂ := fun p => (j * IsAbsPropPred2 ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem core_arithmetic_eq_of_matrix_zmod_lem {f : Matrix α (artinGaloisDef_1040 h) ℤ} {ρ : Matrix α α CoreArithmeticNs2548} {U : MatrixLinearNs2372.AbelianHeightsNs14 h CoreArithmeticNs2548} {u : ℕ → MatrixLinearNs2372.AbelianHeightsNs14 h ℤ}
    (e : ∀ N : ℕ+, matrix_linear_exists_lem_470 N U = IsAbsPropPred2 (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : artinGaloisDef_1040 h → ℤ),
      matrix_linear_exists_lem_470 N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    IsAbsPropPred2 CoreArithmeticNs2548 f * U = ρ * IsAbsPropPred2 CoreArithmeticNs2548 f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [matrix_linear_exists_lem_470, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) {σ} {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} {u} (mk : MatrixLinearNs2372.SchemesCurvesNs244 σ W W u) :
    ∃ U : MatrixLinearNs2372.AbelianHeightsNs14 h CoreArithmeticNs2548, ∀ N : ℕ+, matrix_linear_exists_lem_470 N U = IsAbsPropPred2 (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (core_arithmetic_eq_lem_5790.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.core_arithmetic_ne_zero_lem_468 N N' N'.2 d a b)

end TorsionPoints.P.CoreArithmeticNs2228
