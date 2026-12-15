import Proofs.PolynomialRings.PolynomialRingsNs124ArtinGaloisEq

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs124

open MvPolynomial V.SchemeSetting

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def IsArtinGaloisLtPred4 (i : ℕ) : matrixLinearDef_1236 N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem artin_galois_eq_zero_lem_740 {i : ℕ} (h : i < N) : (IsArtinGaloisLtPred4 N η i : ℂ) = η i := by simp [IsArtinGaloisLtPred4, h]

theorem artin_galois_eq_zero_lem_176 {i : ℕ} (h : N ≤ i) : IsArtinGaloisLtPred4 N η i = 0 := by simp [IsArtinGaloisLtPred4, not_lt.mpr h]

theorem abs_eq_lem_618 : (fun i => (IsArtinGaloisLtPred4 N η i : ℂ)) = IsCoreArithmeticExistsPred22 (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [artin_galois_eq_zero_lem_740 N η h, polynomial_rings_lt_lem_208 N η h]
  · rw [artin_galois_eq_zero_lem_176 N η h, polynomial_rings_eq_zero_lem_136 _ _ (by simpa using h)]
    simp

theorem artin_galois_eq_lem_7776 : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => IsArtinGaloisLtPred4 N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => IsArtinGaloisLtPred4 N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (artin_galois_eq_zero_lem_740 N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, artin_galois_eq_zero_lem_740 N η hi⟩
  rw [this]
  rfl

def schemesCurvesDef_850 (l : Fin T.length) : matrixLinearDef_1236 N η := IsArtinGaloisLtPred4 N η (T.get l)

def core_arithmetic_eq_lem_25240 : ℕ → matrixLinearDef_1236 N η := IsCoreArithmeticExistsPred22 T (IsArtinGaloisLtPred4 N η)

theorem artin_galois_eq_lem_5554 {l : ℕ} (h : l < T.length) : core_arithmetic_eq_lem_25240 N η T l = schemesCurvesDef_850 N η T ⟨l, h⟩ := by
  simp [core_arithmetic_eq_lem_25240, schemesCurvesDef_850, polynomial_rings_eq_lem_6560 _ _ h]

theorem artin_galois_lt_lem_70 : (fun l : Fin T.length => core_arithmetic_eq_lem_25240 N η T l) = schemesCurvesDef_850 N η T := funext fun l => artin_galois_eq_lem_5554 N η T l.2

theorem abs_eq_lem_1266 (hT : ∀ i ∈ T, i < N) (l : ℕ) : (core_arithmetic_eq_lem_25240 N η T l : ℂ) = IsCoreArithmeticExistsPred22 T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [core_arithmetic_eq_lem_25240, polynomial_rings_eq_lem_6560 _ _ h, polynomial_rings_eq_lem_6560 _ _ h, artin_galois_eq_zero_lem_740 N η (hT _ (List.getElem_mem h))]
  · simp [core_arithmetic_eq_lem_25240, polynomial_rings_eq_zero_lem_136 _ _ h]

def WittSubspaceNs1056 : Subalgebra ℚ (matrixLinearDef_1236 N η) := Algebra.adjoin ℚ (Set.range (schemesCurvesDef_850 N η T))

theorem mvpoly_poly_abs_mem_lem_10 (l : ℕ) : core_arithmetic_eq_lem_25240 N η T l ∈ WittSubspaceNs1056 N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [artin_galois_eq_lem_5554 N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [core_arithmetic_eq_lem_25240, polynomial_rings_eq_zero_lem_136 _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem mvpoly_poly_abs_eq_lem_18 (a : matrixLinearDef_1236 N η) (k : ℕ) : aeval (computable_eq_lem_6 a (IsArtinGaloisLtPred4 N η)) (sig T k) = core_arithmetic_eq_lem_25240 N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, core_arithmetic_eq_lem_25240, polynomial_rings_eq_lem_6560 _ _ h]
  · simp [sig, not_lt.mpr h, core_arithmetic_eq_lem_25240, polynomial_rings_eq_zero_lem_136 _ _ h]

def ArtinGaloisNs2000 (D : MvPolynomial ℕ ℤ) (y : matrixLinearDef_1236 N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (computable_eq_lem_6 (aeval (core_arithmetic_eq_lem_25240 N η T) D)⁻¹ (IsArtinGaloisLtPred4 N η)) P = y

def CoreArithmeticNs42 (y : matrixLinearDef_1236 N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (core_arithmetic_eq_lem_25240 N η T) D ≠ 0 ∧ ArtinGaloisNs2000 N η T D y

variable {N η T}

theorem ArtinGaloisNs2000.add {D : MvPolynomial ℕ ℤ} {y z : matrixLinearDef_1236 N η} :
    ArtinGaloisNs2000 N η T D y → ArtinGaloisNs2000 N η T D z → ArtinGaloisNs2000 N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem ArtinGaloisNs2000.mul {D : MvPolynomial ℕ ℤ} {y z : matrixLinearDef_1236 N η} :
    ArtinGaloisNs2000 N η T D y → ArtinGaloisNs2000 N η T D z → ArtinGaloisNs2000 N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem ArtinGaloisNs2000.mvpoly_poly_eq_lem_14 {D : MvPolynomial ℕ ℤ} {y : matrixLinearDef_1236 N η} : ArtinGaloisNs2000 N η T D y → ArtinGaloisNs2000 N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem mvpoly_poly_eq_lem_2554 (D : MvPolynomial ℕ ℤ) (z : ℤ) : ArtinGaloisNs2000 N η T D z := ⟨C z, by simp⟩

theorem mvpoly_poly_eq_lem_1760 (D : MvPolynomial ℕ ℤ) (i : ℕ) : ArtinGaloisNs2000 N η T D (IsArtinGaloisLtPred4 N η i) := ⟨X (i + 1), by simp⟩

theorem mvpoly_poly_eq_lem_900 (D : MvPolynomial ℕ ℤ) : ArtinGaloisNs2000 N η T D (aeval (core_arithmetic_eq_lem_25240 N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem mvpoly_poly_ne_zero_lem_100 (D E : MvPolynomial ℕ ℤ) : ArtinGaloisNs2000 N η T D (aeval (core_arithmetic_eq_lem_25240 N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [mvpoly_poly_abs_eq_lem_18]⟩

theorem ArtinGaloisNs2000.core_arithmetic_eq_lem_72 {D E : MvPolynomial ℕ ℤ} {y : matrixLinearDef_1236 N η} (h : ArtinGaloisNs2000 N η T D y)
    (hE : aeval (core_arithmetic_eq_lem_25240 N η T) E ≠ 0) : ArtinGaloisNs2000 N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (computable_eq_lem_6 (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (computable_eq_lem_6 (aeval (core_arithmetic_eq_lem_25240 N η T) (D * E))⁻¹ (IsArtinGaloisLtPred4 N η))
      (computable_eq_lem_6 (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = computable_eq_lem_6 (aeval (core_arithmetic_eq_lem_25240 N η T) D)⁻¹ (IsArtinGaloisLtPred4 N η) := by
    funext i
    cases i with
    | zero =>
      simp only [polynomial_rings_eq_lem_34, map_mul, aeval_X, aeval_bind₁, mvpoly_poly_abs_eq_lem_18, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem CoreArithmeticNs42.add {y z : matrixLinearDef_1236 N η} : CoreArithmeticNs42 N η T y → CoreArithmeticNs42 N η T z → CoreArithmeticNs42 N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.core_arithmetic_eq_lem_72 hE).add (mul_comm E D ▸ hz.core_arithmetic_eq_lem_72 hD)⟩

theorem CoreArithmeticNs42.mul {y z : matrixLinearDef_1236 N η} : CoreArithmeticNs42 N η T y → CoreArithmeticNs42 N η T z → CoreArithmeticNs42 N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.core_arithmetic_eq_lem_72 hE).mul (mul_comm E D ▸ hz.core_arithmetic_eq_lem_72 hD)⟩

theorem CoreArithmeticNs42.mvpoly_poly_eq_lem_14 {y : matrixLinearDef_1236 N η} : CoreArithmeticNs42 N η T y → CoreArithmeticNs42 N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.mvpoly_poly_eq_lem_14⟩

theorem artin_galois_eq_lem_9272 (z : ℤ) : CoreArithmeticNs42 N η T z := ⟨1, by simp, mvpoly_poly_eq_lem_2554 1 z⟩

theorem CoreArithmeticNs42.pow {y : matrixLinearDef_1236 N η} (hy : CoreArithmeticNs42 N η T y) (n : ℕ) : CoreArithmeticNs42 N η T (y ^ n) := by
  induction n with
  | zero => simpa using artin_galois_eq_lem_9272 (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem artin_galois_eq_lem_6044 {a : matrixLinearDef_1236 N η} (ha : a ∈ WittSubspaceNs1056 N η T) : CoreArithmeticNs42 N η T a := by
  obtain ⟨R, d, hd, h⟩ := mvpoly_poly_exists_lem_166 (schemesCurvesDef_850 N η T) ha
  have hR : aeval (schemesCurvesDef_850 N η T) R = aeval (core_arithmetic_eq_lem_25240 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← artin_galois_lt_lem_70]
    rfl
  have hd' : (d : matrixLinearDef_1236 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (core_arithmetic_eq_lem_25240 N η T) (C (d : ℤ)) = (d : matrixLinearDef_1236 N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (core_arithmetic_eq_lem_25240 N η T) (C (d : ℤ)))⁻¹ * aeval (core_arithmetic_eq_lem_25240 N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (mvpoly_poly_eq_lem_900 _).mul (mvpoly_poly_ne_zero_lem_100 _ _)

theorem artin_galois_eq_lem_518 {a : matrixLinearDef_1236 N η} (ha : a ∈ WittSubspaceNs1056 N η T) (h0 : a ≠ 0) : CoreArithmeticNs42 N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := mvpoly_poly_exists_lem_166 (schemesCurvesDef_850 N η T) ha
  have hR : aeval (schemesCurvesDef_850 N η T) R = aeval (core_arithmetic_eq_lem_25240 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← artin_galois_lt_lem_70]
    rfl
  have hd' : (d : matrixLinearDef_1236 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (core_arithmetic_eq_lem_25240 N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : matrixLinearDef_1236 N η) * (aeval (core_arithmetic_eq_lem_25240 N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (mvpoly_poly_eq_lem_2554 _ _).mul (mvpoly_poly_eq_lem_900 _)

theorem artin_galois_prop_of_coeff_lem_12 {y : matrixLinearDef_1236 N η} (hy : CoreArithmeticNs42 N η T y) (r : Polynomial (WittSubspaceNs1056 N η T)) :
    CoreArithmeticNs42 N η T (r.eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (artin_galois_eq_lem_6044 a.2).mul (hy.pow n)

theorem CoreArithmeticNs42.core_arithmetic_eq_lem_90 {y : matrixLinearDef_1236 N η} (hy : CoreArithmeticNs42 N η T y) (halg : IsAlgebraic (WittSubspaceNs1056 N η T) y) : CoreArithmeticNs42 N η T y⁻¹ := by
  by_cases sumDef_200 : y = 0
  · simpa [sumDef_200] using artin_galois_eq_lem_9272 (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have polynomial_rings_eq_lem_1442 : ((q.coeff 0 : WittSubspaceNs1056 N η T) : matrixLinearDef_1236 N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have h_step_hyp_36240 : q.eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ sumDef_200)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) y *
      ((q.coeff 0 : WittSubspaceNs1056 N η T) : matrixLinearDef_1236 N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h_step_hyp_36240
    change q.divX.eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) y * y + ((q.coeff 0 : WittSubspaceNs1056 N η T) : matrixLinearDef_1236 N η) = 0
      at h_step_hyp_36240
    rw [eq_mul_inv_iff_mul_eq₀ polynomial_rings_eq_lem_1442, eq_neg_of_add_eq_zero_right h_step_hyp_36240, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ sumDef_200, one_mul]
  rw [key]
  exact (artin_galois_prop_of_coeff_lem_12 hy _).mvpoly_poly_eq_lem_14.mul (artin_galois_eq_lem_518 (q.coeff 0).2 polynomial_rings_eq_lem_1442)

end Arithmetic2.SearchHeights.PolynomialRingsNs124
