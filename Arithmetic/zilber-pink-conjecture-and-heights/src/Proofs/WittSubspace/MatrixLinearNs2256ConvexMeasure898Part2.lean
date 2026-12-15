module
public import Proofs.WittSubspace.MatrixLinearNs2256PointsMatrixLinearEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial WittJetPolynomials.WittSubspaceNs716

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def convexMeasureDef_898 (v : ConvexMeasureNs106 dep) : CoreArithmeticNs16 A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem mvpoly_poly_coeff_eq_lem_126 (v : ConvexMeasureNs106 dep) (T : CoreArithmeticNs16 A dep) (s : ℕ) :
    (convexMeasureDef_898 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show convexMeasureDef_898 v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : CombinatoricsGraphNs4 dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : convexMeasureDef_898 v (X u : CoreArithmeticNs16 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def coeffPrimeDef (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : ArtinGaloisNs1088 p ι S :=
  Pi.single l (witt_subspace_prop_lem_328 p i τ)

theorem coeff_eq_lem_86 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (coeffPrimeDef p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [coeffPrimeDef, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, witt_coeff_abs_eq_lem]

theorem witt_subspace_eq_lem_3410 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • coeffPrimeDef p l i τ = coeffPrimeDef p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, coeff_eq_lem_86]
  · rw [WittVector.mul_charP_coeff_succ, coeff_eq_lem_86, coeff_eq_lem_86]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem poly_eq_lem_14 (v : ConvexMeasureNs106 dep) (m : ℕ) (T : CoreArithmeticNs16 A dep) :
    ev A dep (coeffPrimeDef p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (convexMeasureDef_898 v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : convexMeasureDef_898 v (X u : CoreArithmeticNs16 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [ideal_eq_lem_354, coeff_eq_lem_86, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem witt_subspace_eq_lem_1948 {S : Type} [CommRing S] [Algebra A S] {T : CoreArithmeticNs16 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : ArtinGaloisNs1088 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : ArtinGaloisNs1088 p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, matrix_linear_eq_lem_6028, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem poly_coeff_eq_lem_24 [CharP A p] {T : CoreArithmeticNs16 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : ArtinGaloisNs1088 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : ConvexMeasureNs106 dep) (s : ℕ) :
    (ev A dep (coeffPrimeDef p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← witt_subspace_eq_lem_3410, witt_subspace_eq_lem_1948 h0 h, ← pow_one (Polynomial.X : Polynomial A), poly_eq_lem_14,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, mvpoly_poly_coeff_eq_lem_126, frobenius_def]

theorem witt_subspace_eq_lem_2056 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : CoreArithmeticNs16 A dep) :
    ev A dep (coeffPrimeDef p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← matrix_linear_eq_lem_6028 (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [ideal_eq_lem_354, ideal_eq_lem_354, coeff_eq_lem_86, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
