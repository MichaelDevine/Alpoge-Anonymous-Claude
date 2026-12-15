import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmetic1672
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticIff
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial Polynomial
open Lie (matrix_linear_le_of_matrix_lem_2)
open scoped ComplexOrder
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {m : ℕ} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ}

open scoped MatrixOrder in
theorem matrix_linear_eq_of_matrix_lem_72 {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (matrixInjDef H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← matrix_eq_lem_2772]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map matrixInjDef))
theorem complex_analytic_mem_lem_156 (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem matrix_linear_mem_lem_246 (x : IsPolynomialRingsEqPred490 D.n ℝ) : matrixDef_210 D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem submodule_ne_zero_lem_10 (h : D.ArtinGaloisNs1668 U y) : ∀ x ∈ matrixLinearDef_666 U, matrixDef_210 D.L y *ᵥ x ∈ matrixLinearDef_666 U := fun x a => by
  rw [matrix_linear_mem_lem_246]; exact add_mem a (Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 x a)))
theorem matrix_linear_lt_lem_334 (h : y ∈ D.X) {x : IsPolynomialRingsEqPred490 D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ x < 0 := by
  have := (complex_analytic_mem_lem_156 h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem schemes_curves_le_lem_428 (d : D.deriv_sum_eq_of_coeff_lem U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ matrixLinearDef_666 U, f x ∈ W := by
  refine (submodule_iff_lem_198 (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (submodule_iff_lem_144 a) _ (submodule_iff_lem_144 b)
  rwa [matrix_linear_eq_lem_6016] at this
theorem abs_eq_lem_542 (h : D.ArtinGaloisNs1668 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) {z : IsPolynomialRingsEqPred490 D.n ℝ} (a : z ∈ matrixLinearDef_666 U)
    (o : ∀ x ∈ matrixLinearDef_666 U, ∀ x' ∈ matrixLinearDef_666 U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (matrix_linear_lt_lem_334 h.1 n).ne (by
  rw [matrix_linear_eq_lem_2948]
  exact schemes_curves_le_lem_428 d ((dotProductBilin ℝ ℝ).flip (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (submodule_ne_zero_lem_10 h z a))
theorem matrix_linear_mem_lem_152 (x : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 x) = matrixInjDef (coreArithmeticDef_1672 ρ ℝ x) := matrix_eq_lem_1606 ρ x
theorem artin_galois_mem_lem_696 (s : PolynomialRingsNs272 y U (coreArithmeticDef_1672 ρ ℂ)) {x z : IsPolynomialRingsEqPred490 D.n ℝ} (a : x ∈ matrixLinearDef_666 U) (b : z ∈ matrixLinearDef_666 U) :
    coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ x *ᵥ z) = coreArithmeticDef_1672 ρ ℝ x * coreArithmeticDef_1672 ρ ℝ z - coreArithmeticDef_1672 ρ ℝ z * coreArithmeticDef_1672 ρ ℝ x := matrix_inj_eq_lem_32 (by
  rw [← matrix_linear_mem_lem_152, matrix_eq_lem_2468, (s _ (matrix_linear_iff_lem_426.2 a)).1 _ (matrix_linear_iff_lem_426.2 b), map_sub, map_mul, map_mul, matrix_linear_mem_lem_152, matrix_linear_mem_lem_152])
variable (t : D.ArtinGaloisNs1668 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) (s : PolynomialRingsNs272 y U (coreArithmeticDef_1672 ρ ℂ)) (i : Set.InjOn (coreArithmeticDef_1672 ρ ℂ) (core_arithmetic_le_lem U))
include t d s i
theorem sum_eq_lem_32 (w : IsSubmoduleEqPred) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : CoreArithmeticNs1920 m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U)) Set.univ) :
    ∃ H : CoreArithmeticNs1920 m ℝ, H.PosDef ∧ ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 ρ ℝ x)ᵀ * H = -(H * coreArithmeticDef_1672 ρ ℝ (matrixDef_210 D.L y *ᵥ x)) := by
  have h_val_hyp_172 := (complex_analytic_mem_lem_156 t.1).1
  have e : Algebra.adjoin ℂ (coreArithmeticDef_1672 ρ ℂ '' core_arithmetic_le_lem U) = Algebra.adjoin ℂ (Set.range fun x : matrixLinearDef_666 U => matrixInjDef (coreArithmeticDef_1672 ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine submodule_le_lem_38 (W := (Algebra.adjoin ℂ (Set.range fun x : matrixLinearDef_666 U => matrixInjDef (coreArithmeticDef_1672 ρ ℝ x))).toSubmodule.comap (coreArithmeticDef_1672 ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, submodule_iff_lem_144 a⟩, (matrix_linear_mem_lem_152 _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, matrix_linear_iff_lem_426.2 x.2, matrix_linear_mem_lem_152 _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : matrixLinearDef_666 U →ₗ[ℝ] matrixLinearDef_666 U →ₗ[ℝ] matrixLinearDef_666 U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, matrix_linear_iff_lem_510 t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [matrix_linear_le_of_matrix_lem_2, Submodule.coe_add, matrix_linear_eq_lem_7480, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [matrix_linear_le_of_matrix_lem_2, Submodule.coe_smul, matrix_linear_eq_zero_lem_1314, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [matrix_linear_le_of_matrix_lem_2, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [matrix_linear_le_of_matrix_lem_2, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : matrixLinearDef_666 U →ₗ[ℝ] matrixLinearDef_666 U, ∀ x, (θ x).1 = matrixDef_210 D.L y *ᵥ x :=
    ⟨(matrixDef_210 D.L y).mulVecLin.restrict (submodule_ne_zero_lem_10 t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (matrixLinearDef_666 U), ∀ x z, κ x z = x.1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_896 w β θ κ (coreArithmeticDef_1672 ρ ℝ ∘ₗ (matrixLinearDef_666 U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, matrix_eq_lem_1910]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, matrix_linear_eq_lem_4560 h_val_hyp_172, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (matrix_linear_eq_lem_8440 h_val_hyp_172).matrix_linear_le_of_matrix_lem_2])) (fun x z => by rw [hκ, hκ, matrix_linear_eq_lem_2948])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, matrix_eq_lem_1636, matrix_eq_lem_1910 u.1, neg_dotProduct, matrix_linear_eq_lem_2948])
    (fun x z => by
      simp only [hκ, hθ, matrix_linear_mem_lem_246, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        matrix_eq_lem_1636, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact matrix_linear_lt_lem_334 t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (abs_eq_lem_542 t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (matrix_linear_iff_lem_426.2 x.2) (matrix_linear_iff_lem_426.2 z.2) (by
      rw [matrix_linear_mem_lem_152, matrix_linear_mem_lem_152]; exact congrArg matrixInjDef o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (artin_galois_mem_lem_696 s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem core_arithmetic_eq_lem_140 {H : CoreArithmeticNs1920 m ℝ} (p : H.PosDef) (h : ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 ρ ℝ x)ᵀ * H = -(H * coreArithmeticDef_1672 ρ ℝ (matrixDef_210 D.L y *ᵥ x)))
    {a : IsPolynomialRingsEqPred490 D.n ℝ} (a1 : a ∈ matrixLinearDef_666 U) (a2 : ∀ x ∈ matrixLinearDef_666 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = coreArithmeticDef_1672 ρ ℝ a * aeval (coreArithmeticDef_1672 ρ ℝ a * coreArithmeticDef_1672 ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ matrixLinearDef_666 U ⊓ D.pp y, J * coreArithmeticDef_1672 ρ ℝ x = coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ coreArithmeticDef_1672 ρ ℝ x * J = -coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have matrix_deriv_coeff_eq_lem := matrix_linear_iff_lem_426.2 a1
  have a3 : ∀ z ∈ core_arithmetic_le_lem U, matrix_linear_le_of_matrix_lem_2 D.L ℂ (mvpoly_poly_eq_lem_10 a) z = D.artinGaloisDef_152 y *ᵥ z := submodule_le_lem_38 (W := LinearMap.eqLocus (ad D.L ℂ (mvpoly_poly_eq_lem_10 a)).mulVecLin
    (D.artinGaloisDef_152 y).mulVecLin) fun x b => (matrix_eq_lem_2468 _ _).symm.trans ((congrArg mvpoly_poly_eq_lem_10 (a2 _ (submodule_iff_lem_144 b))).trans (matrix_eq_lem_2468 _ _))
  have m : ∀ z ∈ core_arithmetic_le_lem U, -I • D.artinGaloisDef_152 y *ᵥ z ∈ core_arithmetic_le_lem U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ submodule_eq_lem_98 t.2.1 _ matrix_deriv_coeff_eq_lem z b)
  have k : ∀ z ∈ core_arithmetic_le_lem U, -I • coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 a) * coreArithmeticDef_1672 ρ ℂ z - coreArithmeticDef_1672 ρ ℂ z * -I • coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 a) = coreArithmeticDef_1672 ρ ℂ (-I • D.artinGaloisDef_152 y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ matrix_deriv_coeff_eq_lem).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 x))ᴴ * matrixInjDef H = matrixInjDef H * coreArithmeticDef_1672 ρ ℂ (-mvpoly_poly_eq_lem_10 (matrixDef_210 D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, matrix_linear_mem_lem_152, matrix_linear_mem_lem_152, matrix_eq_lem_2772, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := TensorLiouvilleStruct26 (μ := -I • coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 a)) (𝔘 := (core_arithmetic_le_lem U).map (coreArithmeticDef_1672 ρ ℂ)) (H := matrixInjDef H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, submodule_eq_lem_98 t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [matrix_linear_mem_lem_152]
      refine schemes_curves_le_lem_428 d (matrixInjDef.toLinearMap ∘ₗ coreArithmeticDef_1672 ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, matrix_linear_iff_lem_426.2 b, rfl⟩, _, ⟨_, matrix_linear_iff_lem_426.2 c, rfl⟩, by
        rw [← (s _ (matrix_linear_iff_lem_426.2 b)).1 _ (matrix_linear_iff_lem_426.2 c), ← matrix_eq_lem_2468]; exact matrix_linear_mem_lem_152 _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ x = -(D.artinGaloisDef_152 y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_2648 (complex_analytic_mem_lem_156 t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (matrix_linear_exists_lem_1306 c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (matrix_linear_eq_of_matrix_lem_72 p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, matrix_linear_mem_lem_246, ← a2 a a1, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (matrix_linear_iff_lem_426.2 (submodule_ne_zero_lem_10 t _ (submodule_iff_lem_144 b))), rfl⟩, h' _ (submodule_iff_lem_144 b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J matrix_eq_zero_lem_168 => ?_⟩
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hr (matrixInjDef J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, matrix_linear_mem_lem_152, matrix_eq_zero_lem_168, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨matrix_inj_eq_lem_32 (by simpa only [map_mul, map_neg] using mvpolyPolyDef_950), fun x b => ?_⟩
  have prop_fld_68 := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (matrix_linear_iff_lem_426.2 b.1) (Submodule.smul_mem _ (I * c) (matrix_linear_iff_lem_426.2 (matrix_linear_mem_of_submodule_lem_232 t.2.2 x b.1)))
    exact core_arithmetic_eq_lem_9840 _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, PolynomialRingsNs280.artinGaloisDef_152, mulVec_sub, mulVec_smul, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_10982 t.1 b.2,
        show mvpoly_poly_eq_lem_10 (-x) = -mvpoly_poly_eq_lem_10 x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := prop_fld_68 1 (.inl rfl)
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := prop_fld_68 (-1) (.inr rfl)
  simp only [map_sub, map_smul, matrix_linear_mem_lem_152, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  constructor <;> apply matrix_inj_eq_lem_32 <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • witt_subspace_eq_lem_336
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • core_arithmetic_exists_lem_182

end PureShimura.MatrixLinearNs1270
