import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticIff
import Proofs.ArtinGalois.AArtinGaloisIff
import Proofs.LinearRecurrence.KMatrixLinearNs2194

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A.CombinatoricsGraphNs8
open Matrix PureShimura.L Module Real
open PureShimura.W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsMvpolyPolyExistsPred54)
open NormedSpace (exp)
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {y : IsPolynomialRingsEqPred490 n ℝ} {r : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ} {j E P Q T : CoreArithmeticNs1920 m ℝ} {a f : CoreArithmeticNs1920 m ℚ}

theorem matrix_linear_eq_of_has_deriv_lem_4 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (δ : 𝔸) {φ : ℝ → 𝔸}
    (h : ∀ t, HasDerivAt φ (δ * φ t) t) : exp (-δ) * φ 1 = φ 0 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * φ t) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).congr_deriv (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
section
open scoped Matrix.Norms.Operator
theorem matrix_linear_eq_lem_988 (h : j * (j * E) = -E) : exp (-((π / 2) • j)) * (j * E) = E := by
  have := matrix_linear_eq_of_has_deriv_lem_4 ((π / 2) • j) (φ := fun t => cos (π / 2 * t) • E + sin (π / 2 * t) • (j * E)) fun t =>
    ((((hasDerivAt_id' t).const_mul (π / 2)).cos.smul_const E).fun_add
      (((hasDerivAt_id' t).const_mul (π / 2)).sin.smul_const (j * E))).congr_deriv (by
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, h]; module)
  simp only [mul_one, mul_zero, cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_smul, one_smul, zero_add, add_zero] at this
  exact this
theorem matrix_linear_eq_lem_3570 (h : y ∈ matrix_linear_nonempty_lem_12 L) (e : ∀ x, j * r x - r x * j = (2 : ℝ) • r (ad L ℝ y *ᵥ x)) (x : IsPolynomialRingsEqPred490 n ℝ) :
    exp (-((π / 2) • j)) * r (matrixDef_210 L y *ᵥ x) * exp ((π / 2) • j) = r x := by
  have c : ad L ℝ y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ x = -(ad L ℝ y *ᵥ x) := matrix_linear_iff_lem_1210.1 (matrix_linear_eq_lem_5566 h x)
  have := has_deriv_eq_lem_8 ((π / 2) • j) (φ := fun t => r x + r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) - cos (π * t) • r (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x) +
    sin (π * t) • r (ad L ℝ y *ᵥ x)) fun t => (((((hasDerivAt_id' t).const_mul π).cos.smul_const _).const_sub _).fun_add
      (((hasDerivAt_id' t).const_mul π).sin.smul_const _)).congr_deriv (by
      have e2 := e (ad L ℝ y *ᵥ ad L ℝ y *ᵥ x)
      rw [c, map_neg] at e2
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) -((π / 2) • e x) - (π / 2 * (1 - cos (π * t))) • e2 -
        (π / 2 * sin (π * t)) • e (ad L ℝ y *ᵥ x))
  simp only [mul_one, mul_zero, cos_pi, sin_pi, cos_zero, sin_zero, zero_smul, one_smul, add_zero, add_sub_cancel_right, neg_smul,
    sub_neg_eq_add] at this
  rw [matrixDef_210, add_mulVec, one_mulVec, two_smul, add_mulVec, sq, ← mulVec_mulVec, map_add, map_add, ← add_assoc]
  exact this
end

theorem matrix_linear_eq_of_inj_lem_24 (w : BinaryPolynomial.IsSubmoduleEqPred) (h : y ∈ matrix_linear_nonempty_lem_12 L) (sum_le_lem_556 : Function.Injective r) (IsCoreArithmeticEqPred2272 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {v₀ : IsPolynomialRingsEqPred490 m ℂ} (mvpoly_poly_ideal_mem_lem_34 : ∀ v, ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => MatrixLinearNs1270.matrixInjDef (r x)), A *ᵥ v₀ = v)
    (sp : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => MatrixLinearNs1270.matrixInjDef (r x)), A *ᵥ v₀ = 0 → A = 0) :
    ∃ H : CoreArithmeticNs1920 m ℝ, H.PosDef ∧ ∀ x, (r x)ᵀ * H = -(H * r (matrixDef_210 L y *ᵥ x)) :=
  MatrixLinearNs1270.polynomial_rings_prop_of_mvpoly_poly_lem_896 w (K.MatrixLinearNs2220 L) (matrixDef_210 L y).mulVecLin (K.absSumDef_12 L) r matrix_eq_lem_1910 (coeff_abs_eq_zero_lem h) (matrix_linear_eq_lem_8440 h.1).matrix_linear_le_of_matrix_lem_2 matrix_linear_eq_lem_2948 (fun x z u =>
      (matrix_eq_lem_1636 x z u).trans (by rw [matrix_eq_lem_1910 x, mulVec_neg, dotProduct_neg, neg_neg, matrix_linear_eq_lem_2948]; rfl)) (fun x z =>
    show x ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ z = (matrixDef_210 L y *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ z by
      rw [mulVec_mulVec, ← matrix_linear_eq_lem_3284 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]) (fun x d => by
      have := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos d
      rwa [star_trivial, PureShimura.L.matrixMatrixDef_250, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec] at this)
    (fun u e => matrix_linear_eq_zero_lem_210 h (ext_iff_mulVec.2 fun x => (K.linear_recurrence_eq_zero_lem_76 (K.linear_recurrence_eq_zero_lem_42 h fun z => by
      rw [K.matrix_linear_eq_lem_1504, K.linear_recurrence_eq_lem_432, neg_eq_zero]; exact e x z)).trans (zero_mulVec x).symm)) sum_le_lem_556 IsCoreArithmeticEqPred2272 mvpoly_poly_ideal_mem_lem_34 sp
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {k : ℕ} (b : Basis (Fin k) ℝ 𝒜) (s : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] 𝒜)
theorem sum_iff_lem (M : CoreArithmeticNs1920 k ℝ) (v : IsPolynomialRingsEqPred490 k ℝ) : MatrixLinearNs1270.matrixInjDef M *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 (M *ᵥ v) := (matrix_linear_eq_of_matrix_lem_1158 M v).symm
theorem abelian_heights_eq_lem_14 (l : Fin k) : mvpoly_poly_eq_lem_10 (b.repr (b l)) = Pi.single l 1 := funext fun i => by
  by_cases e : l = i <;> simp [mvpoly_poly_eq_lem_10, e, eq_comm]
theorem matrix_linear_eq_lem_7558 {M N : Matrix (Fin m) (Fin k) ℝ} (e : ∀ B, M *ᵥ b.repr B = N *ᵥ b.repr B) : M = N :=
  ext_iff_mulVec.2 fun v => (b.equivFun.surjective v).elim fun B g => g ▸ e B
theorem matrix_exists_lem_198 (g : Algebra.adjoin ℝ (Set.range s) = ⊤) (v : IsPolynomialRingsEqPred490 k ℂ) :
    ∃ A ∈ Algebra.adjoin ℂ (Set.range fun x => MatrixLinearNs1270.matrixInjDef (Algebra.leftMulMatrix b (s x))), A *ᵥ mvpoly_poly_eq_lem_10 (b.repr 1) = v :=
  ⟨∑ l, v l • MatrixLinearNs1270.matrixInjDef (Algebra.leftMulMatrix b (b l)), sum_mem fun l _ => Subalgebra.smul_mem _ (by
    exact Algebra.adjoin_le (S := ((Algebra.adjoin ℂ (Set.range fun x => MatrixLinearNs1270.matrixInjDef (Algebra.leftMulMatrix b (s x)))).restrictScalars ℝ).comap
      (MatrixLinearNs1270.matrixInjDef.comp (Algebra.leftMulMatrix b))) (by rintro _ ⟨x, rfl⟩; exact Algebra.subset_adjoin (R := ℂ) ⟨x, rfl⟩)
      (g.ge (Algebra.mem_top (x := b l)))) _, by
    simp only [sum_mulVec, smul_mulVec, sum_iff_lem, Algebra.leftMulMatrix_mulVec_repr, mul_one, abelian_heights_eq_lem_14]
    exact (pi_eq_sum_univ' v).symm⟩
theorem matrix_eq_lem_1048 : ∀ A ∈ Algebra.adjoin ℂ (Set.range fun x => MatrixLinearNs1270.matrixInjDef (Algebra.leftMulMatrix b (s x))), A *ᵥ mvpoly_poly_eq_lem_10 (b.repr 1) = 0 → A = 0 :=
  fun A g z => ext_of_mulVec_single fun l => by
  obtain ⟨M, u⟩ : ∃ M : CoreArithmeticNs1920 k ℝ, ∀ B, M *ᵥ b.repr B = b.repr (B * b l) :=
    ⟨_, LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulRight ℝ (b l))⟩
  have c : Commute (MatrixLinearNs1270.matrixInjDef M) A := Algebra.commute_of_mem_adjoin_of_forall_mem_commute g (by
    rintro _ ⟨x, rfl⟩
    exact Commute.map (matrix_linear_eq_lem_7558 b fun B => by simp only [← mulVec_mulVec, u, Algebra.leftMulMatrix_mulVec_repr, mul_assoc]) MatrixLinearNs1270.matrixInjDef)
  rw [← abelian_heights_eq_lem_14 b, ← one_mul (b l), ← u, ← sum_iff_lem, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, z, mulVec_zero, zero_mulVec]
theorem push (ι : 𝒜 →ₐ[ℝ] CoreArithmeticNs1920 m ℝ) {H : CoreArithmeticNs1920 k ℝ} (H1 : H.PosDef) : ∃ G : CoreArithmeticNs1920 m ℝ, G.PosDef ∧ ∀ A B,
    (Algebra.leftMulMatrix b A)ᵀ * H = -(H * Algebra.leftMulMatrix b B) → ι B * G = -(G * (ι A)ᵀ) := by
  obtain ⟨p, hp⟩ : ∃ p : Fin m → Matrix (Fin m) (Fin k) ℝ, ∀ i (B : 𝒜), p i *ᵥ b.repr B = ι B *ᵥ Pi.single i 1 :=
    ⟨fun i => of fun u l => ι (b l) u i, fun i B => funext fun u => by
      conv_rhs => rw [← b.sum_repr B, mulVec_single_one, map_sum]
      simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]⟩
  have pl : ∀ i A, ι A * p i = p i * Algebra.leftMulMatrix b A := fun i A => matrix_linear_eq_lem_7558 b fun B => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hp, Algebra.leftMulMatrix_mulVec_repr, hp, mulVec_mulVec, map_mul]
  have s0 := fun i => H1.inv.posSemidef.mul_mul_conjTranspose_same (p i)
  have u := (isUnit_iff_isUnit_det H).1 H1.isUnit
  refine ⟨∑ i, p i * H⁻¹ * (p i)ᴴ, .of_dotProduct_mulVec_pos (posSemidef_sum _ fun i _ => s0 i).1 fun v v0 => ?_, fun A B e => ?_⟩
  · obtain ⟨i, d⟩ := Function.ne_iff.1 v0
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨i, Finset.mem_univ i, ?_⟩
    have := H1.inv.dotProduct_mulVec_pos (x := (p i)ᴴ *ᵥ v) fun z => d (by
      have := dotProduct_mulVec v (p i) (b.repr 1)
      rwa [hp, map_one, one_mulVec, dotProduct_single, mul_one, ← mulVec_transpose, show (p i)ᵀ *ᵥ v = 0 from z, zero_dotProduct] at this)
    rwa [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  · have : Algebra.leftMulMatrix b B * H⁻¹ = -(H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ) := by
      linear_combination (norm := noncomm_ring) H⁻¹ * e * H⁻¹ - nonsing_inv_mul H u * Algebra.leftMulMatrix b B * H⁻¹ -
        H⁻¹ * (Algebra.leftMulMatrix b A)ᵀ * mul_nonsing_inv H u
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pl, Matrix.mul_assoc (p i), this,
      Matrix.mul_assoc _ (p i)ᵀ, ← transpose_mul, pl, transpose_mul, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
end
theorem val_eq_lem_8 (w : BinaryPolynomial.IsSubmoduleEqPred) (h : y ∈ matrix_linear_nonempty_lem_12 L) (sum_le_lem_556 : Function.Injective r) (IsCoreArithmeticEqPred2272 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x) :
    ∃ G : CoreArithmeticNs1920 m ℝ, G.PosDef ∧ ∀ x, r (matrixDef_210 L y *ᵥ x) * G = -(G * (r x)ᵀ) := by
  let 𝒜 := Algebra.adjoin ℝ (Set.range r)
  let b := finBasis ℝ 𝒜
  let s : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] 𝒜 := r.codRestrict 𝒜.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have artin_galois_le_lem_2234 : ∀ x z, s (ad L ℝ x *ᵥ z) = s x * s z - s z * s x := fun x z => Subtype.ext (IsCoreArithmeticEqPred2272 x z)
  obtain ⟨H, H1, H2⟩ := matrix_linear_eq_of_inj_lem_24 (r := (Algebra.leftMulMatrix b).toLinearMap ∘ₗ s) w h
    (fun x z e => sum_le_lem_556 (congrArg Subtype.val (Algebra.leftMulMatrix_injective b e))) (fun x z => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, artin_galois_le_lem_2234, map_sub, map_mul]) (matrix_exists_lem_198 b s (top_unique
      ((Algebra.adjoin_adjoin_coe_preimage (s := Set.range r)).ge.trans (Algebra.adjoin_mono fun A ⟨x, e⟩ => ⟨x, Subtype.ext e⟩))))
    (matrix_eq_lem_1048 b s)
  exact (push b 𝒜.val H1).imp fun G g => ⟨g.1, fun x => g.2 (s x) (s _) (H2 x)⟩

theorem matrix_eq_lem_1370 (φ : ℝ →ₗ[ℚ] ℚ) (f : CoreArithmeticNs1920 m ℚ) (P : CoreArithmeticNs1920 m ℝ) : (artin_galois_iff_lem_86 f * P).map φ = f * P.map φ ∧ (P * artin_galois_iff_lem_86 f).map φ = P.map φ * f :=
  ⟨Matrix.ext fun u v => by simp [artin_galois_iff_lem_86, mul_apply, ← Rat.smul_def], Matrix.ext fun u v => by
    simp only [artin_galois_iff_lem_86, mul_apply, map_apply, map_sum, mul_comm (P _ _), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm (f _ _)]⟩
theorem matrix_irred_ne_zero_lem (e : ∀ φ : ℝ →ₗ[ℚ] ℚ, P.map φ = Q.map φ) : P = Q := Matrix.ext fun u v => sub_eq_zero.1
  ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ (e φ) u v)))
theorem polynomialRingsDef_528 (i : Irreducible (minpoly ℚ a)) {c : CoreArithmeticNs1920 m ℚ} (k : c ∈ Algebra.adjoin ℚ {a}) (d : f ≠ 0) (e : f * c = 0) : c = 0 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at k
  obtain ⟨g, rfl⟩ := k
  refine minpoly.dvd_iff.1 (by_contra fun z => d ?_)
  obtain ⟨u, v, k⟩ := i.coprime_iff_not_dvd.2 z
  have := congrArg (fun q => f * Polynomial.aeval a q) k
  simp only [mul_comm v, map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_one, mul_one, ← mul_assoc] at this
  rw [← this, show f * Polynomial.aeval a g = 0 from e, zero_mul]
theorem matrix_linear_eq_lem_11258 (c : MatrixLinearNs1762 Q T) (e : T * P = P * T) (μ : ℝ) : c.E μ * P = P * c.E μ :=
  c.absDef_436 c (φ := id) (fun t _ v k => by rw [mulVec_mulVec, e, ← mulVec_mulVec, k, mulVec_smul]; rfl) _

theorem matrix_linear_eq_zero_lem_1334 (h : y ∈ matrix_linear_nonempty_lem_12 L) {A G : CoreArithmeticNs1920 m ℝ} (ar : ∀ x, A * r x = r x * A) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) →
    (∀ x, r x * P = 0) → P = 0) (witt_subspace_eq_lem_336 : Q.PosDef) (i : G * Q = 1) (core_arithmetic_exists_lem_182 : ∀ x, (r x)ᵀ * Q = -(Q * r (matrixDef_210 L y *ᵥ x))) (v : IsPolynomialRingsEqPred490 m ℝ)
    (e : ∀ x, r x *ᵥ v = 0) : v = 0 := by
  have matrix_linear_ne_zero_lem_334 : Qᵀ = Q := witt_subspace_eq_lem_336.1
  have o : Q * ∑ l, -(r (matrixDef_210 L y *ᵥ Pi.single l 1) * r (Pi.single l 1)) = ∑ l, (r (Pi.single l 1))ᵀ * Q * r (Pi.single l 1) := by
    simp only [Finset.mul_sum, core_arithmetic_exists_lem_182, mul_neg, neg_mul, mul_assoc]
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 witt_subspace_eq_lem_336 (T := ∑ l, -(r (matrixDef_210 L y *ᵥ Pi.single l 1) * r (Pi.single l 1))) (by
    rw [← matrix_linear_ne_zero_lem_334, ← transpose_mul, matrix_linear_ne_zero_lem_334, o]
    simp only [transpose_sum, transpose_mul, transpose_transpose, matrix_linear_ne_zero_lem_334, mul_assoc])
  have z : ∀ x, r x * c.E 0 = 0 := fun x => ext_iff_mulVec.2 fun u => by
    have t := congrArg (fun s => (c.E 0 *ᵥ u) ⬝ᵥ Q *ᵥ s) (c.matrix_linear_lt_lem_158 0 u)
    rw [← mulVec_mulVec, zero_mulVec]
    generalize c.E 0 *ᵥ u = u at *
    simp only [zero_smul, mulVec_zero, dotProduct_zero] at t
    rw [mulVec_mulVec, o, sum_mulVec, dotProduct_sum] at t
    simp only [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose] at t
    rw [pi_eq_sum_univ' x, map_sum, sum_mulVec]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul, smul_mulVec, show r (Pi.single l 1) *ᵥ u = 0 from by_contra fun d => (witt_subspace_eq_lem_336.dotProduct_mulVec_pos d).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      witt_subspace_eq_lem_336.posSemidef.dotProduct_mulVec_nonneg _).1 t l (Finset.mem_univ l)), smul_zero]
  rw [← c.matrix_linear_eq_zero_lem_1474 (a := 0) (v := v) (by simp [sum_mulVec, neg_mulVec, ← mulVec_mulVec, e]), k _ (matrix_linear_eq_lem_11258 c (by
    exact (Commute.sum_right _ _ _ fun l _ => (Commute.mul_right (ar _) (ar _)).neg_right).symm.eq) 0) (fun x => ?_) z,
    zero_mulVec]
  have t := congrArg transpose (z (matrixDef_210 L y *ᵥ x))
  have t' := core_arithmetic_exists_lem_182 (matrixDef_210 L y *ᵥ x)
  have t'' : (c.E 0)ᵀ * Q = Q * c.E 0 := c.sym _
  rw [coeff_abs_eq_zero_lem h] at t'
  rw [transpose_mul, transpose_zero] at t
  linear_combination (norm := noncomm_ring) G * (c.E 0)ᵀ * t' - G * t * Q - G * t'' * r x - i * c.E 0 * r x - z x
theorem matrix_linear_prop_of_matrix_lem (w : BinaryPolynomial.IsSubmoduleEqPred) (h : y ∈ matrix_linear_nonempty_lem_12 L) (sum_le_lem_556 : Function.Injective r) (IsCoreArithmeticEqPred2272 : ∀ x z, r (ad L ℝ x *ᵥ z) = r x * r z - r z * r x)
    {A S : CoreArithmeticNs1920 m ℝ} {ω : CoreArithmeticNs1920 n ℝ} (ar : ∀ x, A * r x = r x * A) (abs_eq_zero_lem_310 : ∀ x, r (ω *ᵥ x) = A * A * r x) (core_arithmetic_eq_lem_11754 : ω * matrixDef_210 L y = matrixDef_210 L y * ω)
    (ae : A * E = E * A) (complexAnalyticDef_42 : E * E = E) (k : ∀ P, P * A = A * P → (∀ x, P * r x = r x * P) → P * E = E * P ∧
      (E * P = 0 → P = 0) ∧ ((∀ x, r x * P = 0) → P = 0)) (a0 : ∀ v, A *ᵥ v = 0 → v = 0) (s1 : Sᵀ = S)
    (s2 : ∀ x, (r x)ᵀ * S = -(S * r (matrixDef_210 L y *ᵥ x))) (witt_subspace_eq_lem_2272 : Aᵀ * S = -(S * A)) (witt_subspace_eq_lem_3180 : ∀ v, E *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ S *ᵥ v) :
    S.PosDef := by
  have sg : ∀ Q T : CoreArithmeticNs1920 m ℝ, Q.PosDef → Tᵀ * Q = Q * T → T * A = A * T → (∀ x, T * r x = r x * T) →
      (∀ (μ : ℝ) v, E *ᵥ v = v → v ≠ 0 → T *ᵥ v = μ • v → 0 < μ) → (Q * T).PosDef := fun Q T q t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 => by
    obtain ⟨c⟩ := matrix_linear_eq_lem_3580 q t1
    have := c.pos id fun μ e => by
      obtain ⟨u, u0, g⟩ := c.norm_le_of_matrix_abs_lem_2 μ e
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := k _ (matrix_linear_eq_lem_11258 c t2 μ) fun x => matrix_linear_eq_lem_11258 c (matrix_linear_le_lem_2088 x) μ
      obtain ⟨v, d⟩ := not_forall.1 fun z => u0 (by rw [← c.matrix_linear_eq_zero_lem_1474 g, linear_recurrence_eq_lem_500 (ext_iff_mulVec.2 z), zero_mulVec])
      refine matrix_linear_lt_lem_352 μ _ (by rw [mulVec_mulVec, ← mul_assoc, complexAnalyticDef_42]) (zero_mulVec v ▸ d) ?_
      rw [← linear_recurrence_eq_lem_486, ← mulVec_mulVec]; exact c.matrix_linear_lt_lem_158 μ _
    rwa [c.id] at this
  obtain ⟨G, g1, g2⟩ := val_eq_lem_8 w h sum_le_lem_556 IsCoreArithmeticEqPred2272
  obtain ⟨Q, witt_subspace_eq_lem_336, i, i'⟩ : ∃ Q : CoreArithmeticNs1920 m ℝ, Q.PosDef ∧ G * Q = 1 ∧ Q * G = 1 := ⟨G⁻¹, g1.inv,
    mul_nonsing_inv G ((isUnit_iff_isUnit_det G).1 g1.isUnit), nonsing_inv_mul G ((isUnit_iff_isUnit_det G).1 g1.isUnit)⟩
  have core_arithmetic_exists_lem_182 : ∀ x, (r x)ᵀ * Q = -(Q * r (matrixDef_210 L y *ᵥ x)) := fun x => by
    linear_combination (norm := noncomm_ring) Q * g2 x * Q - i' * (r x)ᵀ * Q - Q * r (matrixDef_210 L y *ᵥ x) * i
  have inv := matrix_linear_eq_zero_lem_1334 h ar (fun P u v => (k P u v).2.2) witt_subspace_eq_lem_336 i core_arithmetic_exists_lem_182
  have a2 : A * A * G = G * (Aᵀ * Aᵀ) := sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (inv _ fun x => by
    have t := g2 (ω *ᵥ matrixDef_210 L y *ᵥ x)
    have t' := g2 (matrixDef_210 L y *ᵥ x)
    rw [mulVec_mulVec _ _ ω, ← core_arithmetic_eq_lem_11754, ← mulVec_mulVec, coeff_abs_eq_zero_lem h, abs_eq_zero_lem_310, abs_eq_zero_lem_310, transpose_mul, transpose_mul] at t
    rw [coeff_abs_eq_zero_lem h] at t'
    rw [mulVec_mulVec, show r x * (A * A * G - G * (Aᵀ * Aᵀ)) = 0 by
      linear_combination (norm := noncomm_ring) t - t' * (Aᵀ * Aᵀ) - ar x * A * G - A * ar x * G, zero_mulVec]).trans (zero_mulVec v).symm)
  have a3 : Aᵀ * Aᵀ * Q = Q * (A * A) := by
    linear_combination (norm := noncomm_ring) -(Q * a2 * Q) - i' * Aᵀ * Aᵀ * Q + Q * A * A * i
  have p1 := (sg Q (-(A * A)) witt_subspace_eq_lem_336 (by rw [transpose_neg, transpose_mul, neg_mul, a3, mul_neg]) (by noncomm_ring) (fun x => by
    linear_combination (norm := noncomm_ring) -(A * ar x) - ar x * A) fun μ v e d g => by
      have := witt_subspace_eq_lem_3180 (A *ᵥ v) (by rw [mulVec_mulVec, ← ae, ← mulVec_mulVec, e]) (mt (a0 v) d)
      rw [← vecMul_transpose A v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, witt_subspace_eq_lem_2272, neg_mul, mul_assoc,
        ← mul_neg, ← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
      exact (mul_pos_iff_of_pos_right (witt_subspace_eq_lem_3180 v e d)).1 this).add_posSemidef (witt_subspace_eq_lem_336.posSemidef.conjTranspose_mul_mul_same A)
  rw [conjTranspose_eq_transpose_of_trivial] at p1
  have p2 : ∀ x, (r x)ᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * r (matrixDef_210 L y *ᵥ x)) := fun x => by
    have t := congrArg transpose (ar x)
    have t' := ar (matrixDef_210 L y *ᵥ x)
    rw [transpose_mul, transpose_mul] at t
    linear_combination (norm := noncomm_ring) -(core_arithmetic_exists_lem_182 x * A * A) + t * Q * A + Aᵀ * core_arithmetic_exists_lem_182 x * A - Q * A * t' - Q * t' * A + Aᵀ * Q * t'
  have core_arithmetic_ne_zero_lem_70 : Aᵀ * (Q * -(A * A) + Aᵀ * Q * A) = -((Q * -(A * A) + Aᵀ * Q * A) * A) := by
    linear_combination (norm := noncomm_ring) a3 * A
  generalize Q * -(A * A) + Aᵀ * Q * A = R at *
  obtain ⟨T, rfl⟩ : ∃ T, S = R * T := ⟨R⁻¹ * S, (mul_nonsing_inv_cancel_left R S ((isUnit_iff_isUnit_det R).1 p1.isUnit)).symm⟩
  have matrix_linear_le_lem_512 : Rᵀ = R := p1.1
  refine sg R T p1 (by rw [← s1, transpose_mul, matrix_linear_le_lem_512]) (p1.isUnit.mul_left_cancel (by
    linear_combination (norm := noncomm_ring) witt_subspace_eq_lem_2272 - core_arithmetic_ne_zero_lem_70 * T)) (fun x => p1.isUnit.mul_left_cancel (by
    rw [← coeff_abs_eq_zero_lem h x]; linear_combination (norm := noncomm_ring) s2 (matrixDef_210 L y *ᵥ x) - p2 (matrixDef_210 L y *ᵥ x) * T)) fun μ v e d g => ?_
  have := witt_subspace_eq_lem_3180 v e d
  rw [← mulVec_mulVec, g, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_right (p1.dotProduct_mulVec_pos d)).1 this

theorem nat_deg_exists_lem_2 (w : BinaryPolynomial.IsSubmoduleEqPred) : MatrixLinearNs1676.MatrixStruct18 := by
  rintro D m ρ ψ a y z t e ⟨cut, ⟨pr, a0⟩, convex_measure_eq_lem_564, -, -, sub⟩
  have h := matrix_linear_mem_lem_2604 cut.matrix_linear_eq_lem_14106.2.2.2
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, ω, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058, -⟩ := pr.cm
  obtain ⟨-, -, -, core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := pr.inv 0
  have ty := (cut.inv 0).2.2.2
  obtain ⟨t1, t2⟩ := pr.two 0 y cut.matrix_linear_eq_lem_14106.2.2.2 ty
  obtain ⟨⟨k, IsCoreArithmeticExistsPred468⟩, e0⟩ : (∃ k, ρ k ≠ 0) ∧ e 0 ≠ 0 := by
    obtain ⟨H, φ, c, y', t', -, -, s⟩ := sub 0
    obtain ⟨H', φ', c', e', s1, s2, -, witt_subspace_eq_lem_2272⟩ := s 0
    have := mt (witt_subspace_eq_lem_2272.ideal_mem_of_mvpoly_poly_lem_26.2.2.2 (mvpoly_poly_eq_lem_10 H'.y₀)) fun z => s1.hom.1.1 (inj_ne_zero_lem_10 z)
    exact ⟨not_forall.1 fun z => this (by simp [CoreArithmeticNs3740.matrix_linear_eq_lem_5424, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166, z]), fun z => this (by rw [← s2, z]; simp [CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166])⟩
  let F := (Rat.castHom ℝ).mapMatrix (m := Fin m)
  have CombinatoricsGraphNs938 : ∀ M : CoreArithmeticNs1920 m ℚ, F Mᵀ = (F M)ᵀ := fun _ => rfl
  obtain ⟨r, hr⟩ : ∃ r : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ, ∀ x, r x = ∑ k, x k • artin_galois_iff_lem_86 (ρ k) :=
    ⟨Fintype.linearCombination ℝ fun k => artin_galois_iff_lem_86 (ρ k), fun _ => rfl⟩
  have r1 : ∀ k, r (Pi.single k 1) = F (ρ k) := fun k => by simp [hr, Pi.single_apply]; rfl
  have ex : ∀ f g : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℝ, (∀ k, f (Pi.single k 1) = g (Pi.single k 1)) → ∀ x, f x = g x := fun f g e =>
    LinearMap.congr_fun ((Pi.basisFun ℝ _).ext fun k => by rw [Pi.basisFun_apply, e])
  have h_step_hyp_30392 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, (r x).map φ = ∑ k, (φ ∘ x) k • ρ k := fun φ x => Matrix.ext fun u v => by
    simp only [hr, artin_galois_iff_lem_86, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm (x _), ← Rat.smul_def, map_smul,
      Function.comp, mul_comm (ρ _ _ _)]
  have IsCoreArithmeticEqPred2272 : ∀ x z, r (ad D.L ℝ x *ᵥ z) = r x * r z - r z * r x := fun x z => by
    rw [hr, hr, hr]
    refine sum_eq_of_matrix_lem_116 _ (fun i j => ?_) x z
    change F _ * F _ - F _ * F _ = _
    rw [← map_mul, ← map_mul, ← map_sub, (pr.lie i j).1]
    ext; simp [F, artin_galois_iff_lem_86, Matrix.sum_apply]
  have sum_le_lem_556 : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x z => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1
    fun φ => congrFun (((cut.matrix_linear_eq_lem_14106.1.2 (LinearMap.ker (Fintype.linearCombination ℚ ρ)) fun u v (g : ∑ k, v k • ρ k = 0) =>
      (sum_eq_of_matrix_lem_116 ρ (fun i j => (pr.lie i j).1) u v).trans (by simp [g])).resolve_right fun g => IsCoreArithmeticExistsPred468 (by
        simpa using g.ge (Submodule.mem_top (x := Pi.single k 1)))).le (x := φ ∘ x) ((h_step_hyp_30392 φ x).symm.trans (by simp [z]))) i
  have ar : ∀ x, F a * r x = r x * F a := ex (LinearMap.mulLeft ℝ _ ∘ₗ r) (LinearMap.mulRight ℝ _ ∘ₗ r) fun k =>
    show F a * r _ = r _ * F a by rw [r1, ← map_mul, ← map_mul, (pr.lie k k).2.2]
  have h_step_hyp_19964 : ∀ x, (r x)ᵀ * F ψ = -(F ψ * r x) := ex (LinearMap.mulRight ℝ _ ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap ∘ₗ r)
    (-(LinearMap.mulLeft ℝ _ ∘ₗ r)) fun k => show (r _)ᵀ * F ψ = -(F ψ * r _) by
      rw [r1, ← CombinatoricsGraphNs938, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (pr.lie k k).2.1]
  have h_mem_hyp_1194 : (F a)ᵀ * F ψ = -(F ψ * F a) := by rw [← CombinatoricsGraphNs938, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left matrix_linear_eq_lem_12938]
  have h_step_hyp_48414 : (F ψ)ᵀ = -F ψ := by rw [← CombinatoricsGraphNs938, c1, map_neg]
  have ae : F a * F (e 0) = F (e 0) * F a := by rw [← map_mul, ← map_mul, core_arithmetic_le_lem_2850]
  have key : ∀ P, P * F a = F a * P → (∀ x, P * r x = r x * P) → P * F (e 0) = F (e 0) * P ∧ (F (e 0) * P = 0 → P = 0) ∧
      ((∀ x, r x * P = 0) → P = 0) := fun P p1 p2 => by
    have s := fun φ : ℝ →ₗ[ℚ] ℚ => convex_measure_eq_lem_564 (P.map φ) ((matrix_eq_lem_1370 φ a P).2.symm.trans ((congrArg (·.map φ) p1).trans (matrix_eq_lem_1370 φ a P).1)) fun i =>
      (matrix_eq_lem_1370 φ _ P).2.symm.trans ((congrArg (·.map φ) (r1 i ▸ p2 _ : P * F (ρ i) = F (ρ i) * P)).trans (matrix_eq_lem_1370 φ _ P).1)
    have u : ∀ f, f ≠ 0 → F f * P = 0 → P = 0 := fun f d g => matrix_irred_ne_zero_lem fun φ => (polynomialRingsDef_528 combinatoricsGraphDef_634 (s φ) d ((matrix_eq_lem_1370 φ f P).1.symm.trans
      ((congrArg (·.map φ) g).trans (Matrix.map_zero _ φ.map_zero)))).trans (Matrix.map_zero _ φ.map_zero).symm
    exact ⟨matrix_irred_ne_zero_lem fun φ => (matrix_eq_lem_1370 φ _ P).2.trans ((Algebra.commute_of_mem_adjoin_singleton_of_commute (s φ) core_arithmetic_le_lem_2850.symm).symm.eq.trans
      (matrix_eq_lem_1370 φ _ P).1.symm), u _ e0, fun g => u _ IsCoreArithmeticExistsPred468 (r1 k ▸ g _)⟩
  have zc : ∀ M, M * F a = F a * M → M * z = z * M := fun M => Algebra.commute_of_mem_adjoin_singleton_of_commute polynomial_rings_prop_lem_1164
  have ye : r y * F (e 0) = F (e 0) * r y := matrix_irred_ne_zero_lem fun φ => (matrix_eq_lem_1370 φ _ _).2.trans (Eq.trans (by
    rw [h_step_hyp_30392]; exact (core_arithmetic_le_lem_3670 _).1 ((matrix_iff_lem_134 φ _ y).symm.trans (congrArg _ ty))) (matrix_eq_lem_1370 φ _ _).1.symm)
  rw [MatrixLinearNs1676.MatrixLinearProductsNs, ← hr] 
  rw [← hr] at t1 t2
  change _ * F _ = -F _ at t1
  change ∀ v, F _ *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (F ψ * _) *ᵥ v at t2
  change zᵀ * F ψ + F ψ * z = 0 at combinatoricsGraphDef_290
  change (F ψ * _).PosDef
  have mvpolyPolyDef_950 : ∀ M, M * r y = r y * M → M * F a = F a * M → M * ((2 : ℝ) • r y + z) = ((2 : ℝ) • r y + z) * M := fun M u v => by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u, zc M v]
  have core_arithmetic_eq_lem_9840 := matrix_linear_eq_lem_3570 (r := r) (j := (2 : ℝ) • r y + z) h fun x => by
    rw [IsCoreArithmeticEqPred2272, add_mul, mul_add, zc _ (ar x).symm, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  have prop_fld_68 : F ψ * -((π / 2) • ((2 : ℝ) • r y + z)) = ((π / 2) • ((2 : ℝ) • r y + z))ᵀ * F ψ := by
    rw [transpose_smul, transpose_add, transpose_smul, smul_mul_assoc, add_mul, smul_mul_assoc, h_step_hyp_19964, eq_neg_of_add_eq_zero_left combinatoricsGraphDef_290,
      mul_neg, mul_smul_comm, mul_add, mul_smul_comm]; module
  have matrix_linear_eq_lem_534 := mvpolyPolyDef_950 _ ye.symm ae.symm
  have ja := mvpolyPolyDef_950 _ (ar y) rfl
  generalize (2 : ℝ) • r y + z = j at *
  have x1 := matrix_linear_eq_lem_988 (j := j) (E := F (e 0)) (by rw [← mul_assoc, ← sq, t1])
  have core_arithmetic_le_lem_5742 := artin_galois_eq_of_matrix_lem_90 prop_fld_68
  have core_arithmetic_le_lem_5916 := artin_galois_eq_of_matrix_lem_90 (φ := F a) (M := (π / 2) • j) (N := (π / 2) • j) (by rw [mul_smul_comm, smul_mul_assoc, ja])
  have core_arithmetic_le_lem_306 := core_arithmetic_eq_lem_19690 ((π / 2) • j)
  rw [exp_transpose] at core_arithmetic_le_lem_5742
  generalize exp ((π / 2) • j) = C, exp (-((π / 2) • j)) = C' at *
  have core_arithmetic_le_lem_2382 : ∀ x, C * r x = r (matrixDef_210 D.L y *ᵥ x) * C := fun x => by rw [← core_arithmetic_eq_lem_9840 x, ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_306, one_mul]
  have core_arithmetic_le_lem_2118 : C * F (e 0) = j * F (e 0) := by linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_306 * j * F (e 0) - C * x1
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := key (C * C + 1) (by linear_combination (norm := noncomm_ring) -(C * core_arithmetic_le_lem_5916) - core_arithmetic_le_lem_5916 * C) fun x => by
    rw [add_mul, mul_add, mul_assoc, core_arithmetic_le_lem_2382, ← mul_assoc, core_arithmetic_le_lem_2382, coeff_abs_eq_zero_lem h, mul_assoc, mul_one, one_mul]
  have core_arithmetic_le_lem_1870 := linear_recurrence_eq_lem_500 (linear_recurrence_eq_lem_486.symm.trans (by linear_combination (norm := noncomm_ring) C * core_arithmetic_le_lem_2118 - C * matrix_linear_eq_lem_534 + core_arithmetic_le_lem_2118 * j + j * matrix_linear_eq_lem_534 + t1))
  refine matrix_linear_prop_of_matrix_lem w h sum_le_lem_556 IsCoreArithmeticEqPred2272 (ω := submoduleMatrixMatrixDef_2 ω) ar (ex (r ∘ₗ (submoduleMatrixMatrixDef_2 ω).mulVecLin) (LinearMap.mulLeft ℝ _ ∘ₗ r) fun k =>
    show r (submoduleMatrixMatrixDef_2 ω *ᵥ _) = F a * F a * r _ from ?_) ?_ ae (by rw [← map_mul, core_arithmetic_le_lem_4728]) key (fun v g => ?_) ?_ (fun x => ?_) ?_ fun v g d => ?_
  · rw [r1, ← map_mul, ← map_mul, ← matrix_linear_prop_lem_1058, mulVec_single_one, hr]
    ext; simp [F, artin_galois_iff_lem_86, submoduleMatrixMatrixDef_2, Matrix.sum_apply]
  · have : Commute (submoduleMatrixMatrixDef_2 ω) (ad D.L ℝ y) := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 ω) ∘ₗ matrixDef_478 D.L ℝ)
      (f₂ := LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 ω) ∘ₗ matrixDef_478 D.L ℝ) fun k => show submoduleMatrixMatrixDef_2 ω * ad D.L ℝ _ = ad D.L ℝ _ * submoduleMatrixMatrixDef_2 ω by
        rw [show Pi.basisFun ℝ _ k = matrix_linear_prop_of_prime_lem_26 (Pi.single k 1) from funext fun i => by by_cases g : i = k <;> simp [matrix_linear_prop_of_prime_lem_26, g], matrix_eq_lem_2154, ← matrix_eq_lem_2850,
          ← matrix_eq_lem_2850, matrix_linear_prop_lem_1382]) y
    exact (Commute.one_right _).add_right ((this.pow_right 2).smul_right 2)
  · refine eq_zero_of_mulVec_eq_zero (fun g => a0 ?_) g
    obtain ⟨u, u0, g⟩ := exists_vecMul_eq_zero_iff.2 (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det a).trans g))
    obtain ⟨i, d⟩ := Function.ne_iff.1 u0
    exact polynomialRingsDef_528 combinatoricsGraphDef_634 (Algebra.self_mem_adjoin_singleton ℚ a) (f := of fun _ => u) (fun z => d (congrFun₂ z i i))
      (Matrix.ext fun _ => congrFun g)
  · rw [transpose_mul, h_step_hyp_48414]
    linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_5742 - F ψ * core_arithmetic_le_lem_1870 * C' + F ψ * C * core_arithmetic_le_lem_306
  · rw [mul_assoc, core_arithmetic_le_lem_2382, coeff_abs_eq_zero_lem h, ← mul_assoc, h_step_hyp_19964, neg_mul, mul_assoc]
  · rw [← mul_assoc, h_mem_hyp_1194, neg_mul, mul_assoc, core_arithmetic_le_lem_5916, mul_assoc]
  · have := t2 v g d
    rwa [← mulVec_mulVec, ← congrArg (j *ᵥ ·) g, mulVec_mulVec v j, ← core_arithmetic_le_lem_2118, ← mulVec_mulVec, g, mulVec_mulVec] at this

end PureShimura.LT.A.CombinatoricsGraphNs8
