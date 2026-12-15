import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs1070

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomial Polynomial
open Lie (matrix_linear_le_of_matrix_lem_2)
open scoped ComplexOrder
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem matrix_linear_eq_of_matrix_lem_54 {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    injDef_100 K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem matrix_eq_lem_2404 (K : Type) [Field K] [CharZero K] : matrix_linear_mem_lem_2370 D.L K = injDef_100 K (matrix_linear_mem_lem_2370 D.L ℚ) := by ext; simp [matrix_linear_mem_lem_2370]
theorem matrix_linear_eq_of_sum_lem_10 {κ : Type} [Fintype κ] {x x' : κ → IsPolynomialRingsEqPred490 D.n ℝ} (m : ∀ j, x j ∈ matrixLinearDef_666 U ∧ x' j ∈ matrixLinearDef_666 U) (e : ∀ a ∈ U,
    ∑ j, (matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x' j) • x j = matrix_linear_prop_of_prime_lem_26 a ∧ ∑ j, (matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x j) • x' j = matrix_linear_prop_of_prime_lem_26 a) :
    SchemesCurvesNs286 U (fun j => mvpoly_poly_eq_lem_10 (x j)) fun j => mvpoly_poly_eq_lem_10 (x' j) := by
  have : ∀ {x x' : κ → IsPolynomialRingsEqPred490 D.n ℝ}, (∀ a ∈ U, ∑ j, (matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x' j) • x j = matrix_linear_prop_of_prime_lem_26 a) →
      ∀ a ∈ core_arithmetic_le_lem U, ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ mvpoly_poly_eq_lem_10 (x' j)) • mvpoly_poly_eq_lem_10 (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (matrix_linear_mem_lem_2370 D.L ℂ *ᵥ mvpoly_poly_eq_lem_10 (x' j))).smulRight (mvpoly_poly_eq_lem_10 (x j))) a =
      ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ mvpoly_poly_eq_lem_10 (x' j)) • mvpoly_poly_eq_lem_10 (x j) := fun a => by simp
    rw [← k]
    refine submodule_le_lem_38 (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [matrix_linear_mem_lem_940, mvpoly_poly_eq_lem_10, dotProduct, mulVec]
  exact ⟨fun j => ⟨matrix_linear_iff_lem_426.2 (m j).1, matrix_linear_iff_lem_426.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem matrix_linear_exists_lem_756 (x z : IsPolynomialRingsEqPred490 D.n ℝ) : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L y *ᵥ z = (matrixDef_210 D.L y *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z := by
  simp only [matrix_linear_mem_lem_246, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, matrix_eq_lem_1636, neg_neg]
theorem matrix_linear_exists_lem_794 (t : D.ArtinGaloisNs1668 U y) : ∃ (k : ℕ) (b : Fin k → IsPolynomialRingsEqPred490 D.n ℝ), (∀ j, b j ∈ matrixLinearDef_666 U) ∧
    SchemesCurvesNs286 U (fun j => mvpoly_poly_eq_lem_10 (-(matrixDef_210 D.L y *ᵥ b j))) fun j => mvpoly_poly_eq_lem_10 (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (matrixLinearDef_666 U), ∀ x z, B x z = x.1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ -(matrixDef_210 D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℝ * -matrixDef_210 D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := core_arithmetic_iff_lem_932 B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, matrix_linear_exists_lem_756, matrix_linear_eq_lem_2948])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact matrix_linear_lt_lem_334 t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ matrixLinearDef_666 U, ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ -(matrixDef_210 D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, matrixDef_210 D.L y *ᵥ matrixDef_210 D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, matrix_linear_eq_lem_4560 (complex_analytic_mem_lem_156 t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, matrix_linear_eq_of_sum_lem_10 (fun j => ⟨neg_mem (submodule_ne_zero_lem_10 t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (submodule_iff_lem_144 m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← matrix_linear_exists_lem_756, neg_smul, smul_neg] using
    congrArg (matrixDef_210 D.L y *ᵥ ·) (e _ (submodule_ne_zero_lem_10 t _ (submodule_iff_lem_144 m)))
structure MatrixLinearNs342 (U : MatrixLinearNs1520 D.n) (p k : CoreArithmeticNs1920 D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ z
  inv : matrix_linear_mem_lem_2370 D.L ℚ * k = 1
theorem matrix_linear_eq_lem_8120 {p k : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs342 U p k) :
    SchemesCurvesNs286 U (fun j => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (p *ᵥ Pi.single j 1))) fun j => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → IsPolynomialRingsEqPred490 D.n ℚ} {a}, ∑ j, (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (matrix_linear_prop_of_prime_lem_26 a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (x' j)) • matrix_linear_prop_of_prime_lem_26 (x j) = matrix_linear_prop_of_prime_lem_26 a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [matrix_eq_lem_2404 ℝ, matrix_linear_prop_of_prime_lem_26, dotProduct, mulVec]
  refine matrix_linear_eq_of_sum_lem_10 (fun j => ⟨submodule_iff_lem_144 (h.m _), submodule_iff_lem_144 (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [matrix_linear_eq_lem_2948 a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem submodule_mem_of_matrix_lem {ι : Type} [Fintype ι] {R : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (IsPolynomialRingsEqPred490 D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176]
  | add _ _ _ _ p q =>
    rw [matrix_linear_le_of_matrix_lem_2] at p q ⊢; rw [matrix_linear_eq_lem_7480, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [matrix_linear_le_of_matrix_lem_2] at p ⊢; rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem inj_tot_deg_eq_lem (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (injDef_100 (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem matrix_linear_mem_lem_298 (x : IsPolynomialRingsEqPred490 D.n ℚ) : coreArithmeticDef_1672 X ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = injDef_100 ℂ (X x) := by rw [matrix_eq_lem_1794, matrix_eq_lem_1150]
theorem witt_subspace_mem_lem_22 (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, coreArithmeticDef_1672 X ℂ (matrix_linear_le_of_matrix_lem_2 D.L ℂ x z) = coreArithmeticDef_1672 X ℂ x * coreArithmeticDef_1672 X ℂ z - coreArithmeticDef_1672 X ℂ z * coreArithmeticDef_1672 X ℂ x := submodule_mem_of_matrix_lem (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← matrix_eq_lem_2468, matrix_linear_eq_lem_6016, matrix_linear_mem_lem_298, matrix_linear_mem_lem_298, matrix_linear_mem_lem_298, r x a z b, ← matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def mvpoly_poly_coeff_le_lem_92 (n m : ℕ) := n * (IsSubmoduleMatrixCardExistsPred m * n.factorial ^ 2 * (IsSubmoduleMatrixCardExistsPred n).factorial) * m.factorial
theorem core_arithmetic_eq_lem_20328 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.CoreArithmeticNs236 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) {a : IsPolynomialRingsEqPred490 D.n ℝ}
    (a1 : a ∈ matrixLinearDef_666 U) (a2 : ∀ x ∈ matrixLinearDef_666 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs342 U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 X ℝ x)ᵀ * H = -(H * coreArithmeticDef_1672 X ℝ (matrixDef_210 D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ mvpoly_poly_coeff_le_lem_92 D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := matrix_linear_eq_lem_8120 h
  have rc := witt_subspace_mem_lem_22 r
  have artin_galois_le_lem_2234 := submodule_eq_lem_98 t.1.2.1
  have c1 : injDef_100 ℂ C = ∑ j, coreArithmeticDef_1672 X ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (p *ᵥ Pi.single j 1))) * coreArithmeticDef_1672 X ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, matrix_linear_mem_lem_298, ← matrix_linear_eq_of_matrix_lem_1010]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have tot_deg_exists_of_mvpoly_poly_lem_8 := matrix_linear_mem_lem_298 (X := X)
  replace hH : ∀ x ∈ matrixLinearDef_666 U, (coreArithmeticDef_1672 X ℂ (mvpoly_poly_eq_lem_10 x))ᴴ * matrixInjDef H = matrixInjDef H * coreArithmeticDef_1672 X ℂ (mvpoly_poly_eq_lem_10 (-(matrixDef_210 D.L y *ᵥ x))) := fun x b => by
    rw [matrix_eq_lem_1606, matrix_eq_lem_1606, map_neg]
    exact (congrArg (· * _) (matrix_eq_lem_2772 (coreArithmeticDef_1672 X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := matrix_linear_eq_of_matrix_lem_72 hp
  generalize coreArithmeticDef_1672 X ℂ = R, matrixInjDef H = G at rc c1 tot_deg_exists_of_mvpoly_poly_lem_8 hH hp
  obtain ⟨l, b, mvpoly_poly_eq_lem_1986, g⟩ := matrix_linear_exists_lem_794 t.1
  have c2 : G * injDef_100 ℂ C = ∑ j, (R (mvpoly_poly_eq_lem_10 (b j)))ᴴ * G * R (mvpoly_poly_eq_lem_10 (b j)) := by
    rw [c1.trans (f.matrix_linear_eq_lem_2540 g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) matrix_linear_eq_lem_2948),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (mvpoly_poly_eq_lem_1986 j), mul_assoc]; rfl
  have matrix_linear_eq_lem_12938 : ∀ v, injDef_100 ℂ C *ᵥ v = 0 → ∀ x ∈ core_arithmetic_le_lem U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (mvpoly_poly_eq_lem_10 (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (mvpoly_poly_eq_lem_10 (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (mvpoly_poly_eq_lem_10 (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have combinatoricsGraphDef_634 : (injDef_100 ℂ C)ᴴ * G = G * injDef_100 ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have combinatoricsGraphDef_290 : ∀ z ∈ core_arithmetic_le_lem U, R z * injDef_100 ℂ C = injDef_100 ℂ C * R z := fun z e => by
    have := f.matrix_linear_eq_lem_2540 f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := matrix_linear_le_of_matrix_lem_2 D.L ℂ z) (B := fun x => -matrix_linear_le_of_matrix_lem_2 D.L ℂ z x)
      (fun x a => ⟨artin_galois_le_lem_2234 z e x a, neg_mem (artin_galois_le_lem_2234 z e x a)⟩) fun a b => by rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1636, neg_dotProduct, matrix_linear_eq_lem_2948]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : injDef_100 ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, injDef_100 ℂ A *ᵥ v = 0 → injDef_100 ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    inj_tot_deg_eq_lem ℂ (ext_of_mulVec_single fun i => by
      rw [matrix_linear_eq_of_matrix_lem_1010, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_1010, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := polynomial_rings_eventually_lem_74 (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := matrix_linear_iff_of_submodule_lem_24 (Module.End.eigenspace (injDef_100 ℂ C).toLin' l)
      have q := poly_exists_lem_24 p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ core_arithmetic_le_lem U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← combinatoricsGraphDef_290 z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := polynomial_rings_le_lem_176 fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show injDef_100 ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact matrix_linear_eq_lem_6506 this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (injDef_100 ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, combinatoricsGraphDef_634, ← mulVec_mulVec, mulVec_mulVec v, ← matrix_linear_eq_of_matrix_lem_1010, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem abelianHeightsDef_260 (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => tot_deg_exists_of_mvpoly_poly_lem_8 x ▸ matrix_linear_eq_lem_12938 v z _ (matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 e))) complexAnalyticDef_128, fun ψ z => ?_⟩
  rw [linear_recurrence_eq_of_matrix_lem_16 complexAnalyticDef_38 (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end PureShimura.MatrixLinearNs1270
