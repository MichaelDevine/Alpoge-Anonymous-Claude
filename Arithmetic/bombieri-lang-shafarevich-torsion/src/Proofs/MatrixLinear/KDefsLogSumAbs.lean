import Mathlib

noncomputable section

open Matrix MvPolynomial

namespace ProjectiveVarieties.K

structure LogSumAbsStruct (E L : Type) [Field E] [Field L] where
  P : Type
  e : P → E →+* L
  v : P → AbsoluteValue L ℝ
  sum_le_lem_288 : ∀ p, IsNonarchimedean (v p)
  nat : ∀ p (n : ℕ), n ≠ 0 → v p n = 1
  fin : ∀ x, {p | 1 < v p (e p x)}.Finite
  prod : ∀ x ≠ 0, ∑ᶠ p, Real.log (v p (e p x)) = 0

section Defs
variable {E L R ι σ Λ : Type} [Field E] [Field L] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def IsPrimeIffPred22 (v : AbsoluteValue L ℝ) (k : Matrix ι ι L) : Prop := (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

def norm_integral_eq_of_measurable_lem (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : ℝ := ⨆ I : σ → ι, v (S.submatrix I id).det

def IsMatrixDetAbsNeZeroPred2 (A : LogSumAbsStruct E L) (g : A.P → Matrix ι ι L) : Prop := (∀ p, (g p).det ≠ 0) ∧ {p | ¬ IsPrimeIffPred22 (A.v p) (g p)}.Finite

def deg_ne_lem (A : LogSumAbsStruct E L) (g : A.P → Matrix ι ι L) (S : Matrix ι σ E) : ℝ :=
  -∑ᶠ p, Real.log (norm_integral_eq_of_measurable_lem (A.v p) (g p * S.map (A.e p)))

def IsLinIndepMatrixMatrixEqZeroPred (A : LogSumAbsStruct E L) (g : A.P → Matrix ι ι L) (T : Set ι) (a : ℝ) : Prop := ∀ (s : ℕ) (S : Matrix ι (Fin s) E),
  LinearIndependent E Sᵀ → (∀ i ∉ T, S i = 0) → deg_ne_lem A g S ≤ a * s

def arithmeticAction (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := ∑ J, (∏ s, g (I s) (J s)) * x J

def artin_galois_eq_lem_7166 (A : LogSumAbsStruct E L) (g : A.P → Matrix ι ι L) (x : (Fin m → ι) → E) : ℝ :=
  -∑ᶠ p, Real.log (⨆ I, A.v p (arithmeticAction (g p) (A.e p ∘ x) I))

def WittSubspaceNs122 (κ : ι → Λ) (g : Matrix ι ι R) : Prop := ∀ i j, κ i ≠ κ j → g i j = 0

def wt (I : Fin m → ι) (i : ι) : ℕ := (Finset.univ.filter fun s => I s = i).card

def IsMatrixSumExistsPred2 (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) : Prop := ∃ c : (Fin m → ι) → ℕ, c ≠ 0 ∧ (∀ I, x I = 0 → c I = 0) ∧
  ∀ i, d * ∑ I, c I * wt I i = (∑ I, c I) * n i

def polynomial_rings_prop_of_mvpoly_poly_lem_412 (n : ι → ℕ) (g : Matrix ι ι R) : R :=
  ∏ t ∈ Finset.range (∑ i, n i), (g.submatrix (Subtype.val : {i // t < n i} → ι) Subtype.val).det

def lead (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := if d * ∑ s, n (I s) = ∑ i, n i ^ 2 then x I else 0

end Defs

def IsMatrixPropPred40 (Q : ∀ (E L ι : Type) [Field E] [Field L] [Fintype ι] [DecidableEq ι] (A : LogSumAbsStruct E L)
    (_ : A.P → Matrix ι ι L), Prop) : Prop := ∀ (E L ι : Type) [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Fintype ι]
  [DecidableEq ι] (A : LogSumAbsStruct E L) g, IsMatrixDetAbsNeZeroPred2 A g → Q E L ι A g

def Local2 : Prop := ∀ (L ι σ Λ : Type) [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (v : AbsoluteValue L ℝ), IsNonarchimedean v → (∀ (k : Matrix ι ι L) (S : Matrix ι σ L) (h : Matrix σ σ L),
    (IsPrimeIffPred22 v k → norm_integral_eq_of_measurable_lem v (k * S) = norm_integral_eq_of_measurable_lem v S ∧ IsPrimeIffPred22 v k⁻¹ ∧ ∀ (m : ℕ) (x : (Fin m → ι) → L),
      ⨆ I, v (arithmeticAction k x I) = ⨆ I, v (x I)) ∧ norm_integral_eq_of_measurable_lem v (S * h) = norm_integral_eq_of_measurable_lem v S * v h.det ∧ (LinearIndependent L Sᵀ → 0 < norm_integral_eq_of_measurable_lem v S) ∧
      ∀ f : σ → ι, (∀ i ∉ Set.range f, S i = 0) → norm_integral_eq_of_measurable_lem v S = v (S.submatrix f id).det) ∧
  ∀ (F : Subfield L) (κ : ι → Λ) (n : ι → ℕ) (g : Matrix ι ι L), WittSubspaceNs122 κ g → (∀ i j, g i j ∈ F) → ∃ k b, g = k * b ∧ IsPrimeIffPred22 v k ∧
    WittSubspaceNs122 κ k ∧ WittSubspaceNs122 κ b ∧ ∀ i j, k i j ∈ F ∧ b i j ∈ F ∧ (n i < n j → b i j = 0)

def MatrixDetProdStruct12 : Prop := ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (m d : ℕ) (n : ι → ℕ) (g h : Matrix ι ι R)
  (x : (Fin m → ι) → R), arithmeticAction (g * h) x = arithmeticAction g (arithmeticAction h x) ∧ arithmeticAction 1 x = x ∧
    (∀ c : ι → R, polynomial_rings_prop_of_mvpoly_poly_lem_412 n (diagonal c) = ∏ i, c i ^ n i ∧ ∀ I, arithmeticAction (diagonal c) x I = (∏ i, c i ^ wt I i) * x I) ∧
    (WittSubspaceNs122 n h → polynomial_rings_prop_of_mvpoly_poly_lem_412 n (g * h) = polynomial_rings_prop_of_mvpoly_poly_lem_412 n g * polynomial_rings_prop_of_mvpoly_poly_lem_412 n h ∧ polynomial_rings_prop_of_mvpoly_poly_lem_412 n hᵀ = polynomial_rings_prop_of_mvpoly_poly_lem_412 n h ∧ (IsUnit h.det → IsUnit (polynomial_rings_prop_of_mvpoly_poly_lem_412 n h))) ∧
    (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), φ ∘ arithmeticAction g x = arithmeticAction (g.map φ) (φ ∘ x) ∧ φ (polynomial_rings_prop_of_mvpoly_poly_lem_412 n g) = polynomial_rings_prop_of_mvpoly_poly_lem_412 n (g.map φ)) ∧
    ((∀ i j, n i < n j → g i j = 0) → (∀ i j, h i j = if n i = n j then g i j else 0) → polynomial_rings_prop_of_mvpoly_poly_lem_412 n g = polynomial_rings_prop_of_mvpoly_poly_lem_412 n h ∧
      ((∀ I, x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) → 0 < d → lead d n (arithmeticAction g x) = arithmeticAction h (lead d n x) ∧
        ∀ I, arithmeticAction g x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)))

def IsLinIndepSubmoduleMatrixExistsPred4 : Prop := IsMatrixPropPred40 fun E _ ι _ _ _ _ A g => ∃ δ : Submodule E (ι → E) → ℝ, BddAbove (Set.range δ) ∧
  (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) ∧ ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E),
    LinearIndependent E Sᵀ → deg_ne_lem A g S = δ (Submodule.span E (Set.range Sᵀ)) ∧
      (Function.support fun p => Real.log (norm_integral_eq_of_measurable_lem (A.v p) (g p * S.map (A.e p)))).Finite

def SubmoduleStruct2 : Prop := ∀ (E V : Type) [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (δ : Submodule E V → ℝ), BddAbove (Set.range δ) → (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) →
    ∃ N, ∃ ε > 0, ∀ U, δ U ≤ δ N ∧ (¬ U ≤ N → δ U + ε ≤ δ N)

def CoreArithmeticNs144 : Prop := ∀ (E L E' : Type) [Field E] [Field L] [IsAlgClosed L] [Field E'] [CharZero E] [Algebra E E']
  [FiniteDimensional E E'] [IsGalois E E'] (A : LogSumAbsStruct E L), ∃ (A' : LogSumAbsStruct E' L) (π : A'.P → A.P) (c : ℕ), 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : A.P → Matrix ι ι L), IsMatrixDetAbsNeZeroPred2 A g → IsMatrixDetAbsNeZeroPred2 A' (g ∘ π) ∧
      (∀ T a, IsLinIndepMatrixMatrixEqZeroPred A g T a → IsLinIndepMatrixMatrixEqZeroPred A' (g ∘ π) T (c * a)) ∧
        ∀ (m : ℕ) (x : (Fin m → ι) → E), x ≠ 0 → artin_galois_eq_lem_7166 A' (g ∘ π) (algebraMap E E' ∘ x) = c * artin_galois_eq_lem_7166 A g x

def SumStruct110 : Prop := ∀ (ι σ : Type) [Fintype ι] [Fintype σ] [Nonempty σ] (w : σ → ι → ℚ), ∃ c : σ → ℚ, (∀ s, 0 ≤ c s) ∧
  ∑ s, c s = 1 ∧ ∀ t, (∑ s, c s • w s) ⬝ᵥ (∑ s, c s • w s) ≤ (∑ s, c s • w s) ⬝ᵥ w t

def MatrixDetSumStruct16 : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [IsAlgClosed Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (κ : ι → Λ)
  (x : (Fin m → ι) → Ω), x ≠ 0 → ∃ (h : Matrix ι ι Ω) (d : ℕ) (n : ι → ℕ), WittSubspaceNs122 κ h ∧ h.det ≠ 0 ∧ 0 < d ∧
    (∀ I, arithmeticAction h x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) ∧ ∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k),
      WittSubspaceNs122 κ l → WittSubspaceNs122 n l → l.det ≠ 0 → IsMatrixSumExistsPred2 d n (arithmeticAction l (φ ∘ lead d n (arithmeticAction h x)))

def IsMatrixLinearPropPred36 (Q : ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m _d : ℕ) (_ : ι → ℕ) (_ : ι → Λ)
    (_ : (Fin m → ι) → Ω), Prop) : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m d : ℕ)
  (n : ι → ℕ) (κ : ι → Λ) (x : (Fin m → ι) → Ω), (∀ i j, κ i = κ j → n i = n j) →
    (∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k), WittSubspaceNs122 κ l → l.det ≠ 0 → IsMatrixSumExistsPred2 d n (arithmeticAction l (φ ∘ x))) →
      Q Ω ι Λ m d n κ x

def MatrixLinearCoverNs : Prop := ∀ (K ι Λ : Type) [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (κ : ι → Λ)
  (g : Matrix ι ι K), WittSubspaceNs122 κ g → ∃ (k k' : Matrix ι ι O) (c : ι → K), WittSubspaceNs122 κ k ∧ WittSubspaceNs122 κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
    g = k.map O.subtype * diagonal c * k'.map O.subtype

def IsMvpolyPolyMatrixExistsPred42 : Prop := IsMatrixLinearPropPred36 fun Ω ι _ _ _ _ _ _ d n κ x => ∀ (K : Type) [Field K] (φ : Ω →+* K)
  (O : ValuationSubring K) (l : Matrix ι ι K), (∀ c, φ c ∈ O) → WittSubspaceNs122 κ l → l.det ≠ 0 →
    ∃ I, O.valuation (polynomial_rings_prop_of_mvpoly_poly_lem_412 n l) ≤ O.valuation (arithmeticAction l (φ ∘ x) I) ^ d

def mvpoly_poly_eq_lem_28 {R σ : Type} [CommRing R] (P Q : MvPolynomial σ R) : R :=
  ∑ α ∈ P.support, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α

def MvpolyPolyMatrixStruct44 : Prop := (∀ (R σ : Type) [CommRing R] [Fintype σ] (M : Matrix σ σ R) (P Q : MvPolynomial σ R),
  mvpoly_poly_eq_lem_28 P (aeval (fun i => ∑ j, C (M i j) * X j) Q) = mvpoly_poly_eq_lem_28 (aeval (fun i => ∑ j, C (M j i) * X j) P) Q) ∧
    ∀ (σ : Type) (P : MvPolynomial σ ℚ), P ≠ 0 → mvpoly_poly_eq_lem_28 P P ≠ 0

def ArtinGaloisNs10 : Prop := IsMatrixLinearPropPred36 fun _ ι _ _ _ _ _ m d n κ x => ∃ (i : ℕ) (f : MvPolynomial (Fin m → ι) ℚ), 0 < i ∧
  f.IsHomogeneous (i * d) ∧ aeval x f ≠ 0 ∧ ∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) (y : (Fin m → ι) → k),
    WittSubspaceNs122 κ l → l.det ≠ 0 → aeval (arithmeticAction l y) f = polynomial_rings_prop_of_mvpoly_poly_lem_412 n l ^ i * aeval y f

def IsMvpolyPolyMatrixNeZeroPred18 : Prop := IsMatrixPropPred40 fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m d i : ℕ) (n : ι → ℕ)
  (x : (Fin m → ι) → E) (f : MvPolynomial (Fin m → ι) ℚ) [CharZero E], (∀ p, WittSubspaceNs122 κ (g p)) →
  (∀ l, IsLinIndepMatrixMatrixEqZeroPred A g {j | κ j = l} (a l)) → 0 < d → 0 < i → (∀ I, x I ≠ 0 → ∑ j, n j ^ 2 ≤ d * ∑ s, n (I s)) →
  f.IsHomogeneous (i * d) → aeval (lead d n x) f ≠ 0 → (∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) y, WittSubspaceNs122 κ l →
    WittSubspaceNs122 n l → l.det ≠ 0 → aeval (arithmeticAction l y) f = polynomial_rings_prop_of_mvpoly_poly_lem_412 n l ^ i * aeval y f) → d * artin_galois_eq_lem_7166 A g x ≤ ∑ j, n j * a (κ j)

def WittSubspaceNs34 : Prop := IsMatrixPropPred40 fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m : ℕ) (l : Fin m → Λ)
  (x : (Fin m → ι) → E), (∀ p, WittSubspaceNs122 κ (g p)) → (∀ l, IsLinIndepMatrixMatrixEqZeroPred A g {j | κ j = l} (a l)) → x ≠ 0 →
    (∀ I, x I ≠ 0 → κ ∘ I = l) → artin_galois_eq_lem_7166 A g x ≤ ∑ s, a (l s)

def MatrixLinearNs30 : Prop := IsMatrixPropPred40 fun E L ι _ _ _ _ A g => ∀ F : A.P → Subfield L, (∀ p, (∀ x, A.e p x ∈ F p) ∧
    ∀ i j, g p i j ∈ F p) → ∃ (s r : ℕ) (h : Matrix ι (Fin s ⊕ Fin r) E) (h' : Matrix (Fin s ⊕ Fin r) ι E)
  (k : A.P → Matrix ι (Fin s ⊕ Fin r) L) (k' : A.P → Matrix (Fin s ⊕ Fin r) ι L) (a : A.P → Matrix (Fin s) (Fin s) L)
  (b : A.P → Matrix (Fin s) (Fin r) L) (c : A.P → Matrix (Fin r) (Fin r) L) (ε : ℝ), h * h' = 1 ∧ h' * h = 1 ∧ 0 < ε ∧
    (∀ p, g p * h.map (A.e p) = k p * fromBlocks (a p) (b p) 0 (c p) ∧ k p * k' p = 1 ∧ k' p * k p = 1 ∧
      ∀ i j, A.v p (k p i j) ≤ 1 ∧ A.v p (k' p j i) ≤ 1 ∧ k p i j ∈ F p ∧ k' p j i ∈ F p) ∧
    IsMatrixDetAbsNeZeroPred2 A c ∧ IsLinIndepMatrixMatrixEqZeroPred A c Set.univ (-ε) ∧ (IsMatrixDetAbsNeZeroPred2 A fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) ∧
    IsLinIndepMatrixMatrixEqZeroPred A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inl) 0 ∧
    IsLinIndepMatrixMatrixEqZeroPred A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inr) (-ε) ∧
    (deg_ne_lem A g (1 : Matrix ι ι E) ≤ 0 → ¬ IsLinIndepMatrixMatrixEqZeroPred A g Set.univ 0 → 0 < s ∧ 0 < r)

end ProjectiveVarieties.K
