import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisNe
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : CoreArithmeticNs1920 n A} {x y Z Z' : IsPolynomialRingsEqPred490 n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def IsMultiplicativeSpectrumPoint (S : Set (Fin l → ℤ)) (g : CoreArithmeticNs1920 n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def LinearRecurrenceNs128 (S : Set (Fin l → ℤ)) (x : IsPolynomialRingsEqPred490 n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem IsMultiplicativeSpectrumPoint.mul (a : IsMultiplicativeSpectrumPoint H S g) (b : IsMultiplicativeSpectrumPoint H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : IsMultiplicativeSpectrumPoint H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem IsMultiplicativeSpectrumPoint.matrix_linear_eq_lem_120 (a : IsMultiplicativeSpectrumPoint H S g) (b : LinearRecurrenceNs128 H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : LinearRecurrenceNs128 H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem IsMultiplicativeSpectrumPoint.add (a : IsMultiplicativeSpectrumPoint H S g) (b : IsMultiplicativeSpectrumPoint H S g') : IsMultiplicativeSpectrumPoint H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem IsMultiplicativeSpectrumPoint.smul (a : IsMultiplicativeSpectrumPoint H S g) (c : A) : IsMultiplicativeSpectrumPoint H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem IsMultiplicativeSpectrumPoint.map (a : IsMultiplicativeSpectrumPoint H S g) (τ : A →+* B) : IsMultiplicativeSpectrumPoint H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem LinearRecurrenceNs128.add (a : LinearRecurrenceNs128 H S x) (b : LinearRecurrenceNs128 H S y) : LinearRecurrenceNs128 H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem LinearRecurrenceNs128.smul (a : LinearRecurrenceNs128 H S x) (c : A) : LinearRecurrenceNs128 H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (a : LinearRecurrenceNs128 H S x) : LinearRecurrenceNs128 H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem LinearRecurrenceNs128.map (a : LinearRecurrenceNs128 H S x) (τ : A →+* B) : LinearRecurrenceNs128 H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem linear_recurrence_eq_lem_772 (h : 0 ∈ S) (d : Fin n → A) : IsMultiplicativeSpectrumPoint H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem matrix_sum_eq_lem_22 (x : IsPolynomialRingsEqPred490 n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem LinearRecurrenceNs128.ad (a : LinearRecurrenceNs128 H S x) : IsMultiplicativeSpectrumPoint H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (matrix_sum_eq_lem_22 x i j ▸ e)
  rw [H.matrixLinearDef_1292 c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem IsMultiplicativeSpectrumPoint.witt_subspace_prop_lem_2 (M : AddSubmonoid (Fin l → ℤ)) (a : IsMultiplicativeSpectrumPoint H M g) (r : IsRegular g.det) (b : IsMultiplicativeSpectrumPoint H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : IsMultiplicativeSpectrumPoint H S k := by
  have m : ∀ q : Polynomial A, IsMultiplicativeSpectrumPoint H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact linear_recurrence_eq_lem_772 M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_90 (M : AddSubmonoid (Fin l → ℤ)) (a : IsMultiplicativeSpectrumPoint H M g) (u : IsUnit g.det) : IsMultiplicativeSpectrumPoint H M g⁻¹ :=
  a.witt_subspace_prop_lem_2 M u.isRegular (by rw [nonsing_inv_mul _ u]; exact linear_recurrence_eq_lem_772 M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def nat_deg_exists_lem_2 : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem matrix_linear_iff_of_matrix_lem_60 : CoreArithmeticNs3732 H μ g ↔ IsMultiplicativeSpectrumPoint H (nat_deg_exists_lem_2 μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem matrix_linear_le_lem_816 (a : CoreArithmeticNs3732 H μ g) (b : CoreArithmeticNs3732 H μ g') : CoreArithmeticNs3732 H μ (g * g') :=
  matrix_linear_iff_of_matrix_lem_60.2 ((matrix_linear_iff_of_matrix_lem_60.1 a).mul (matrix_linear_iff_of_matrix_lem_60.1 b) fun _ s _ t => (nat_deg_exists_lem_2 μ).add_mem s t)
theorem det_eq_lem (a : CoreArithmeticNs3732 H μ g) (u : IsUnit g.det) : CoreArithmeticNs3732 H μ g⁻¹ := matrix_linear_iff_of_matrix_lem_60.2 ((matrix_linear_iff_of_matrix_lem_60.1 a).core_arithmetic_eq_lem_90 _ u)
theorem linear_recurrence_eq_of_det_lem_2 (a : CoreArithmeticNs3732 H μ g) (r : IsRegular g.det) (b : CoreArithmeticNs3732 H μ (k * g)) : CoreArithmeticNs3732 H μ k :=
  matrix_linear_iff_of_matrix_lem_60.2 ((matrix_linear_iff_of_matrix_lem_60.1 a).witt_subspace_prop_lem_2 _ r (matrix_linear_iff_of_matrix_lem_60.1 b) fun _ s _ t => (nat_deg_exists_lem_2 μ).add_mem s t)
theorem IsCoreArithmeticEqPred1214 (a : CoreArithmeticNs3732 H μ g) (τ : A →+* B) : CoreArithmeticNs3732 H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem matrix_sum_eq_lem_132 (τ : A →+* B) (v : IsPolynomialRingsEqPred490 n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [matrix_sum_eq_lem_22]
theorem linear_recurrence_eq_lem_50 (τ : A →+* B) (G : CoreArithmeticNs1920 n A) (v : IsPolynomialRingsEqPred490 n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem linear_recurrence_eq_lem_36 (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : IsPolynomialRingsEqPred490 n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : IsPolynomialRingsEqPred490 n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      linear_recurrence_eq_lem_50, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem det_eq_of_matrix_lem_126 (a : IsArtinGaloisNeZeroPred6 H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem linear_recurrence_eq_lem_854 : IsArtinGaloisNeZeroPred6 H Λ (1 : CoreArithmeticNs1920 n A) := ⟨⟨isUnit_one, fun x => by simp⟩, linear_recurrence_eq_lem_772 (H := H) (S := Λ) Λ.zero_mem _⟩
theorem linear_recurrence_eq_lem_954 (a : IsArtinGaloisNeZeroPred6 H Λ g) (b : IsArtinGaloisNeZeroPred6 H Λ g') : IsArtinGaloisNeZeroPred6 H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.MatrixLinearNs2814.mul a.1.2 b.1.2⟩, IsMultiplicativeSpectrumPoint.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem linear_recurrence_eq_lem_872 (a : IsArtinGaloisNeZeroPred6 H Λ g) : IsArtinGaloisNeZeroPred6 H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1.2 (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a))⟩,
  IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_90 Λ.toAddSubmonoid a.2 (det_eq_of_matrix_lem_126 a)⟩
theorem polynomial_rings_prop_lem_392 (a : IsArtinGaloisNeZeroPred6 H Λ g) (τ : A →+* B) : IsArtinGaloisNeZeroPred6 H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using linear_recurrence_eq_lem_36 τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, IsMultiplicativeSpectrumPoint.map (H := H) (S := Λ) a.2 τ⟩
theorem sum_iff_lem_76 (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem linear_recurrence_eq_lem_474 (τ : A →+* B) : (coeffDef_30 p H μ A).map τ = coeffDef_30 p H μ B := by
  rw [coeffDef_30, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem matrix_eq_lem_2368 (r : IsRegular (p : A)) (e : coeffDef_30 p H μ A * g = coeffDef_30 p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem matrix_eq_lem_2352 {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure ArtinGaloisNs636 : Prop where
  k : IsUnit (matrix_linear_mem_lem_2370 H.L A).det
  complex_analytic_ne_zero_lem_6 : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem ideal_matrix_prime_exists_lem (τ : A →+* B) : (matrix_linear_mem_lem_2370 H.L A).map τ = matrix_linear_mem_lem_2370 H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem IsMatrixLinearPropPred (s : MatrixLinearNs1452.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A := by
  refine ⟨(matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (matrix_linear_mem_lem_2370 H.L A).det = (matrix_linear_mem_lem_2370 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (ideal_matrix_prime_exists_lem _))).symm
  exact ⟨d A ▸ u _ (fun z => s.matrix_linear_mem_lem_2370 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def PolynomialRingsNs1498 (A : Type) [CommRing A] : CoreArithmeticNs1920 n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def MatrixLinearNs16 (A : Type) [CommRing A] : CoreArithmeticNs1920 n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def computable_eq_lem_48 (g : CoreArithmeticNs1920 n A) : CoreArithmeticNs1920 n A := MatrixLinearNs16 H μ A * g * MatrixLinearNs16 H μ A + (1 - MatrixLinearNs16 H μ A)
theorem CoreArithmeticNs170 : MatrixLinearNs16 H μ A * MatrixLinearNs16 H μ A = MatrixLinearNs16 H μ A := by
  rw [MatrixLinearNs16, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem convexMeasureDef_422 (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : IsPolynomialRingsEqPred490 n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, matrix_sum_eq_lem_22, matrix_sum_eq_lem_22, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.matrixLinearDef_1292 q j i z, add_dotProduct])]; ring
theorem matrix_eq_zero_lem_24 : (MatrixLinearNs16 H (-μ) A)ᵀ * matrix_linear_mem_lem_2370 H.L A = matrix_linear_mem_lem_2370 H.L A * MatrixLinearNs16 H μ A := Matrix.ext fun i j => by
  rw [MatrixLinearNs16, MatrixLinearNs16, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [matrix_linear_mem_lem_2370, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.matrixLinearDef_1292 i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.matrixLinearDef_1292 j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace ArtinGaloisNs636
variable (G : ArtinGaloisNs636 H μ A)
include G
theorem map (τ : A →+* B) : ArtinGaloisNs636 H μ B := ⟨(τ.map_det (matrix_linear_mem_lem_2370 H.L A)).trans (congrArg det (ideal_matrix_prime_exists_lem τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.complex_analytic_ne_zero_lem_6.map τ, G.w⟩
theorem mvpoly_poly_eq_lem_14 : ArtinGaloisNs636 H (-μ) A := ⟨G.k, G.complex_analytic_ne_zero_lem_6, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem IsCoreArithmeticEqPred2 : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.complex_analytic_ne_zero_lem_6))
theorem core_arithmetic_eq_of_tendsto_lem (h : ∀ y, y ⬝ᵥ matrix_linear_mem_lem_2370 H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show matrix_linear_mem_lem_2370 H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.core_arithmetic_eq_of_tendsto_lem fun z => by
  rw [L.matrix_linear_eq_lem_12614, L.matrix_linear_eq_lem_7996, e, sub_self, mul_zero, trace_zero])
theorem schemesCurvesDef_666 (a : IsMultiplicativeSpectrumPoint H S (ad H.L A x)) : LinearRecurrenceNs128 H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [matrix_sum_eq_lem_22, matrix_sum_eq_lem_22]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.matrixLinearDef_1292 c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (LinearRecurrenceNs128.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem core_arithmetic_eq_zero_lem_780 : ∃ h, ad H.L A h = PolynomialRingsNs1498 H μ A := by
  obtain ⟨h, e⟩ : ∃ h, matrix_linear_mem_lem_2370 H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * PolynomialRingsNs1498 H μ A).trace :=
    ⟨(matrix_linear_mem_lem_2370 H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - PolynomialRingsNs1498 H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.matrix_linear_eq_lem_12614, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (PolynomialRingsNs1498 H μ A *ᵥ x) = PolynomialRingsNs1498 H μ A * ad H.L A x - ad H.L A x * PolynomialRingsNs1498 H μ A := fun x => Matrix.ext fun i j => by
    rw [PolynomialRingsNs1498, Matrix.sub_apply, diagonal_mul, mul_diagonal, matrix_sum_eq_lem_22, matrix_sum_eq_lem_22, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.matrixLinearDef_1292 q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.core_arithmetic_eq_of_tendsto_lem fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.matrix_linear_eq_lem_12614, sub_mulVec, L.matrix_linear_eq_lem_7996, d, L.matrix_linear_eq_lem_4996, L.matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : IsPolynomialRingsEqPred490 n A := G.core_arithmetic_eq_zero_lem_780.choose
theorem linear_recurrence_eq_lem_392 : ad H.L A G.h = PolynomialRingsNs1498 H μ A := G.core_arithmetic_eq_zero_lem_780.choose_spec
theorem linear_recurrence_eq_lem_362 : LinearRecurrenceNs128 H {0} G.h := G.schemesCurvesDef_666 (G.linear_recurrence_eq_lem_392 ▸ linear_recurrence_eq_lem_772 (Set.mem_singleton 0) _)
theorem abs_eq_zero_lem_232 (τ : A →+* B) (G' : ArtinGaloisNs636 H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [matrix_sum_eq_lem_132, linear_recurrence_eq_lem_392, linear_recurrence_eq_lem_392, PolynomialRingsNs1498, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem abs_prod_exists_lem_2 (a : IsMultiplicativeSpectrumPoint H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : AbelianHeightsNs112 H μ Λ Z) : IsMultiplicativeSpectrumPoint H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := LinearRecurrenceNs128.ad fun i e => (a i e).1
theorem matrixLinearDef_184 (a : AbelianHeightsNs112 H μ Λ Z) (b : AbelianHeightsNs112 H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).matrix_linear_eq_lem_120 (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem det_eq_lem_342 {Z'' : IsPolynomialRingsEqPred490 n A} (a : AbelianHeightsNs112 H μ Λ Z) (b : AbelianHeightsNs112 H μ Λ Z') (c : AbelianHeightsNs112 H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.abs_prod_exists_lem_2 ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem artin_galois_eq_lem_10166 (a : AbelianHeightsNs112 H μ Λ Z) (b : AbelianHeightsNs112 H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.matrix_linear_eq_lem_4996, G.matrixLinearDef_184 b a, L.sum_eq_zero_lem_176]
  simp only [ex, L.matrix_linear_eq_lem_7480, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.det_eq_lem_342 a a b,
    G.det_eq_lem_342 a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (ad H.L A Z * ad H.L A Z')
omit G in
theorem torus_fourier_ne_zero_lem : ex H (0 : IsPolynomialRingsEqPred490 n A) = 1 := by simp [ex, L.sum_eq_zero_lem_176]
theorem core_arithmetic_eq_lem_22888 (a : AbelianHeightsNs112 H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.artin_galois_eq_lem_10166 (LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, torus_fourier_ne_zero_lem]
theorem linear_recurrence_eq_lem_504 (τ : A →+* B) (Z : IsPolynomialRingsEqPred490 n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.IsCoreArithmeticEqPred2).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).IsCoreArithmeticEqPred2
  rw [ex, ex, matrix_sum_eq_lem_132, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem linear_recurrence_eq_lem_116 (a : AbelianHeightsNs112 H μ Λ Z) : IsArtinGaloisNeZeroPred6 H Λ (ex H Z) := by
  have s : IsMultiplicativeSpectrumPoint H Λ (ad H.L A Z) := LinearRecurrenceNs128.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.core_arithmetic_eq_lem_22888 a)), fun x => ?_⟩, ((linear_recurrence_eq_lem_772 (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (IsMultiplicativeSpectrumPoint.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.det_eq_lem_342 a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.matrix_linear_eq_lem_4996, zero_mulVec, L.sum_eq_zero_lem_176] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_lem_4996]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := matrix_eq_lem_2352 G.complex_analytic_ne_zero_lem_6.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.IsCoreArithmeticEqPred2 • (a * (b * a) - b * (a * a))
theorem combinatorics_graph_eq_lem_158 (a : AbelianHeightsNs112 H μ Λ Z) (b : AbelianHeightsNs112 H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.matrixLinearDef_184 a b, mulVec_zero, smul_zero, add_zero]
theorem linear_recurrence_eq_lem_610 (a : AbelianHeightsNs112 H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.matrix_eq_lem_1910, linear_recurrence_eq_lem_392]
    ext i
    by_cases z : Z i = 0
    · simp [PolynomialRingsNs1498, mulVec_diagonal, z]
    · simp [PolynomialRingsNs1498, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.matrixLinearDef_184 a a, smul_zero, add_zero]
end ArtinGaloisNs636

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
