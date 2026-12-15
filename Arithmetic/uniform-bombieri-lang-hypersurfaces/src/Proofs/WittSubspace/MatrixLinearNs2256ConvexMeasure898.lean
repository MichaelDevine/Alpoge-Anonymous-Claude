module
public import Proofs.MatrixLinear.MatrixLinearNs2256PointsMatrixLinearEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial WittJetPolynomials.WittSubspaceNs716

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def convexMeasureDef_898 (v : ConvexMeasureNs106 dep) : CoreArithmeticNs16 A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem mvpoly_poly_coeff_eq_lem_126 (v : ConvexMeasureNs106 dep) (T : CoreArithmeticNs16 A dep) (s : ℕ) : (convexMeasureDef_898 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [convexMeasureDef_898, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', convexMeasureDef_898, aeval_X, ← convexMeasureDef_898]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def coeffPrimeDef (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : ArtinGaloisNs1088 p ι S := Pi.single l (witt_subspace_prop_lem_328 p i τ)

theorem coeff_eq_lem_86 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (coeffPrimeDef p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold coeffPrimeDef
  by_cases h : l' = l
  · subst h
    simp [witt_coeff_abs_eq_lem]
  · simp [h]

theorem witt_subspace_eq_lem_3410 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • coeffPrimeDef p l i τ = coeffPrimeDef p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff_eq_lem_86]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff_eq_lem_86, coeff_eq_lem_86]
    simp [(Fact.out : p.Prime).ne_zero]

theorem poly_eq_lem_14 (v : ConvexMeasureNs106 dep) (m : ℕ) (T : CoreArithmeticNs16 A dep) :
    ev A dep (coeffPrimeDef p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (convexMeasureDef_898 v T) := by
  have : ev A dep (coeffPrimeDef p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (convexMeasureDef_898 v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [ideal_eq_lem_354, coeff_eq_lem_86, AlgHom.comp_apply, convexMeasureDef_898, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem witt_subspace_eq_lem_1948 {S : Type} [CommRing S] [Algebra A S] {T : CoreArithmeticNs16 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : ArtinGaloisNs1088 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : ArtinGaloisNs1088 p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, matrix_linear_eq_lem_6028, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem poly_coeff_eq_lem_24 [CharP A p] {T : CoreArithmeticNs16 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : ArtinGaloisNs1088 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : ConvexMeasureNs106 dep) (s : ℕ) :
    (ev A dep (coeffPrimeDef p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := poly_eq_lem_14 (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← witt_subspace_eq_lem_3410, witt_subspace_eq_lem_1948 h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, mvpoly_poly_coeff_eq_lem_126, frobenius_def]

theorem witt_subspace_eq_lem_2056 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : CoreArithmeticNs16 A dep) :
    ev A dep (coeffPrimeDef p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (coeffPrimeDef p l (dep l) τ) = ev A dep (0 : ArtinGaloisNs1088 p ι S) := by
    refine algHom_ext fun u => ?_
    rw [ideal_eq_lem_354, ideal_eq_lem_354, coeff_eq_lem_86, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, matrix_linear_eq_lem_6028]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
