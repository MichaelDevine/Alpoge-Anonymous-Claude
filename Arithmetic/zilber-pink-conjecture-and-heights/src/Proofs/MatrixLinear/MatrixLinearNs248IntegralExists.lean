import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs248
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224)

theorem IsIntegralExistsPred {m n : ℕ} {A : CoreArithmeticNs1920 m ℚ} {B : CoreArithmeticNs1920 n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem polynomial_rings_eq_lem_24 {n : ℕ} (T : CoreArithmeticNs1920 n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (artin_galois_iff_lem_86 T) P = artin_galois_iff_lem_86 (Polynomial.aeval T P) :=
  let φ : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : CoreArithmeticNs1920 n ℚ →ₐ[ℤ] CoreArithmeticNs1920 n ℝ) T P
theorem matrix_linear_exists_of_lin_indep_matrix_lem : IsSubmoduleAbsExistsPred50 := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [polynomial_rings_eq_lem_24, matrix_linear_eq_of_mvpoly_poly_lem_8 b (t := 0) (fun ω w => (IsIntegralExistsPred (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [IsIntegralExistsPred h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem mvpoly_poly_eq_lem_4 {D₀ D : PolynomialRingsNs280} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, euclid_norm_eq_lem_8 D y' (π *ᵥ u) ≤ euclid_norm_eq_lem_8 D₀ y u) (core_arithmetic_eq_lem_23628 : ∀ v x z, euclid_norm_eq_lem_8 D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = euclid_norm_eq_lem_8 D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : CoreArithmeticNs2696 b D₀ y t P) : CoreArithmeticNs2696 b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, polynomial_rings_le_lem_1128⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 polynomial_rings_le_lem_1128
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := polynomial_rings_le_lem_1128 (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← core_arithmetic_eq_lem_23628, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem matrix_linear_eq_lem_13502 : IsMatrixLinearEqPred190 := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.euclid_norm_eq_lem_8 (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    mvpoly_poly_eq_lem_4 (fun x k => ⟨i.symm.core_arithmetic_mem_lem_6 x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.core_arithmetic_mem_lem_6 x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.matrix_linear_mem_lem_2370, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem ideal_prime_eq_lem_30 : IsMvpolyPolyIdealIffPred24 := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, core_arithmetic_ne_zero_lem_70, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := convexMeasureDef_26 s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := sum_exists_lem_242 D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, core_arithmetic_ne_zero_lem_70])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (polynomial_rings_exists_of_coeff_lem_6 s₁).ne'))).1
  have tendsto_norm_eventually_lem := mvpolyPolyIdealDef_138 (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, mvpoly_poly_eq_lem_4 (π := e i * submoduleMatrixMatrixDef_2 ι) (s := s i) (fun x abelianHeightsDef_260 =>
    ⟨by rw [mulVec_mulVec, (S i).mvpolyPolyIdealDef_138, abelianHeightsDef_260], by rw [mulVec_mulVec, ← tendsto_norm_eventually_lem, g, ← Matrix.mul_assoc, u'], fun complexAnalyticDef_38 => ?_⟩) (S i).ad ?_ ?_
    (fun v => (MatrixLinearNs1370.matrix_linear_eq_lem_7760 (p i) (S i) y v).trans_le (MatrixLinearNs1370.matrix_linear_le_lem_1596 m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [matrix_linear_eq_lem_12614, ← abelianHeightsDef_260, ← (S i).mvpolyPolyIdealDef_138, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at complexAnalyticDef_38
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, tendsto_norm_eventually_lem] at A
    exact (matrix_linear_eq_lem_12614 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using complexAnalyticDef_38))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, submodule_abs_mem_lem_16 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change submoduleMatrixMatrixDef_2 t * _ = _ * submoduleMatrixMatrixDef_2 t₀
    rw [← Matrix.mul_assoc, ← matrix_linear_eq_lem_3062 E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_eq_lem_2850, E, matrix_eq_lem_2850]
  · rw [MatrixLinearNs1370.matrix_linear_eq_lem_7760 (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, tendsto_norm_eventually_lem]

end PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs248
