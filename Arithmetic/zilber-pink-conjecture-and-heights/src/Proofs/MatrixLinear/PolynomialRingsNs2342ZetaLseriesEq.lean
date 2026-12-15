import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticNs742

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
open Matrix Complex BinaryPolynomial PureShimura.L
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
open Lie (matrix_linear_le_of_matrix_lem_2)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem zeta_lseries_eq_lem_74 (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem core_arithmetic_eq_lem_12784 (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : PolynomialRingsNs280} {g g' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem submodule_mem_lem_210 {x : IsPolynomialRingsEqPred490 D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ ArtinGaloisLocNs U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem submodule_mem_lem_240 {W : Submodule K (AbelianHeightsNs14 g K)} (h : ∀ x ∈ U, matrix_linear_prop_lem_860 K (ρ x) ∈ W) : ∀ x ∈ ArtinGaloisLocNs U K, coreArithmeticDef_1672 ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (coreArithmeticDef_1672 ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show coreArithmeticDef_1672 ρ K _ ∈ W
    rw [matrix_eq_lem_1150]; exact h x a)
theorem matrix_linear_mem_lem_2612 : ∀ x ∈ ArtinGaloisLocNs U K, coreArithmeticDef_1672 ρ K x ∈ Algebra.adjoin K (matrix_linear_prop_lem_860 K '' insert i (ρ '' U)) :=
  submodule_mem_lem_240 (W := (Algebra.adjoin K (matrix_linear_prop_lem_860 K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem ideal_eventually_lem : Algebra.adjoin K (matrix_linear_prop_lem_860 K '' insert i (ρ '' U)) ≤ mvpoly_poly_card_le_lem_30 K (CoreArithmeticNs742 U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem matrix_linear_eq_lem_11590 : core_arithmetic_le_lem U = ArtinGaloisLocNs U ℂ := by simp only [core_arithmetic_le_lem, matrix_eq_lem_1794]
theorem matrix_linear_eq_zero_lem_1000 (x x' : IsPolynomialRingsEqPred490 D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem submodule_abs_mem_lem_4 (h : Real D U ρ y τ) : ∀ x ∈ ArtinGaloisLocNs U K, matrix_linear_le_lem_12 (coreArithmeticDef_1672 ρ K x) = -coreArithmeticDef_1672 ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [matrix_eq_lem_1150]
    exact (matrix_mem_lem_208 K _).symm.trans ((congrArg _ (matrix_linear_iff_lem_166.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [matrix_linear_le_lem_12]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [matrix_linear_le_lem_12, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [matrix_linear_le_lem_12, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem matrix_linear_mem_lem_1904 (h : Real D U ρ y τ) : ∀ x ∈ ArtinGaloisLocNs U K, ∀ z ∈ ArtinGaloisLocNs U K,
    coreArithmeticDef_1672 ρ K (ad D.L K x *ᵥ z) = coreArithmeticDef_1672 ρ K x * coreArithmeticDef_1672 ρ K z - coreArithmeticDef_1672 ρ K z * coreArithmeticDef_1672 ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [matrix_linear_eq_zero_lem_1000, matrix_eq_lem_1150, matrix_eq_lem_1150, matrix_eq_lem_1150, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (matrix_linear_prop_lem_860 K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [sum_eq_zero_lem_176]
  | add _ _ _ _ p q => rw [matrix_linear_eq_lem_7480, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem sum_iff_lem (h : Real D U ρ y τ) :
    ∀ x ∈ matrixLinearDef_666 U, artinGaloisDef_132 τ * coreArithmeticDef_1672 ρ ℝ x - coreArithmeticDef_1672 ρ ℝ x * artinGaloisDef_132 τ = (2 : ℝ) • coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = coreArithmeticDef_1672 ρ ℝ := LinearMap.ext fun x =>
    (submodule_iff_lem_198 (U := ⊤) (W := LinearMap.eqLocus r (coreArithmeticDef_1672 ρ ℝ))).2 (fun x _ => (a x).trans (matrix_linear_eq_lem_9902 ρ x).symm) matrix_linear_mem_lem_2534
  exact this ▸ b

theorem matrix_linear_mem_lem_1112 (l1 : MatrixLinearNs2372.coefficientNorm) : IsMatrixLinearMemPred40 := fun D g U ρ y τ h x a => ⟨by
  rw [matrix_linear_mem_lem_246, map_add, map_smul, ← sum_iff_lem h _ (matrix_linear_mem_of_submodule_lem_232 h.1.1.2.2 x a), matrixMatrixDef_250, neg_mul, neg_neg, mul_assoc,
    zeta_lseries_eq_lem_74 ((l1 g).1 _ h.2.1).1 (sum_iff_lem h x a), mul_neg, ← mul_assoc, core_arithmetic_eq_lem_18068, submodule_abs_mem_lem_4 h x a]
  noncomm_ring, sum_iff_lem h x a⟩

theorem matrix_linear_mem_lem_150 (h : Real D U ρ y τ) :
    ∀ x ∈ core_arithmetic_le_lem U, matrixInjDef (artinGaloisDef_132 τ) * coreArithmeticDef_1672 ρ ℂ x - coreArithmeticDef_1672 ρ ℂ x * matrixInjDef (artinGaloisDef_132 τ) = (2 : ℂ) • coreArithmeticDef_1672 ρ ℂ (D.artinGaloisDef_152 y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg matrixInjDef (sum_iff_lem h _ (submodule_iff_lem_144 a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = _ from (matrix_eq_lem_2468 _ _).symm, matrix_eq_lem_1606, matrix_eq_lem_1606, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem norm_le_of_matrix_abs_lem_2 (h : y ∈ D.X) {x : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.artinGaloisDef_152 y *ᵥ x = s • x := by
  have h3 : D.artinGaloisDef_152 y * D.artinGaloisDef_152 y ^ 2 = -D.artinGaloisDef_152 y := by
    have := congrArg matrixInjDef (complex_analytic_mem_lem_156 h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.artinGaloisDef_152 y * D.mvpoly_poly_coeff_ne_zero_lem y = I • D.mvpoly_poly_coeff_ne_zero_lem y := by
      simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.artinGaloisDef_152 y * D.pm y = -I • D.pm y := by
      simp only [PolynomialRingsNs280.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem matrix_eq_lem_2304 (t : ℂ ≃+* ℂ) (x : IsPolynomialRingsEqPred490 D.n ℂ) : coreArithmeticDef_1672 ρ ℂ (t ∘ x) = t.mapMatrix (coreArithmeticDef_1672 ρ ℂ x) := by
  ext a b; simp [coreArithmeticDef_1672, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem polynomial_rings_eq_lem_4332 (l1 : MatrixLinearNs2372.coefficientNorm) (h : Real D U ρ y τ) {m : ℕ} (Φ : AbelianHeightsNs14 g ℂ →ₐ[ℂ] CoreArithmeticNs1920 m ℂ) : PolynomialRingsNs272 y U (Φ.toLinearMap ∘ₗ coreArithmeticDef_1672 ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (matrix_linear_mem_lem_1904 h x (matrix_linear_eq_lem_11590.le a) z (matrix_linear_eq_lem_11590.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := norm_le_of_matrix_abs_lem_2 h.1.1.1 e
    have c := matrix_linear_mem_lem_150 h x a
    rw [e, map_smul, smul_smul] at c
    have j : matrixInjDef (artinGaloisDef_132 τ) * matrixInjDef (artinGaloisDef_132 τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (coreArithmeticDef_1672 ρ ℂ _) ^ 2 = 0
    rw [matrix_eq_lem_2304, ← map_pow, ← map_pow, core_arithmetic_eq_lem_12784 j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem abs_mem_lem_380 (h : CoreArithmeticNs1252 y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), matrix_linear_le_lem_12 m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [matrix_linear_iff_lem_166.1 h.im.2.1, matrix_linear_iff_lem_166.1 (h.re.2.2.2.1 x a).1]
theorem abs_mem_lem_206 (h : CoreArithmeticNs1252 y U ρ τ i) : i ∈ MatrixLinearNs1248 U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
