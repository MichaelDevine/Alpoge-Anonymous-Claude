import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def IsSuppSubsetPred2 (y : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ) (w : ArtinGaloisJoinNs (CoreArithmeticNs2806 (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k))))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N, (⟨Q, h⟩ : submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p _ N y w

variable (n) in
def polynomialRingsDef_454 (i : Fin s) (v : ConvexMeasureNs106 (fun _ : ι => n)) : ConvexMeasureNs106 (absDef_140 ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def polynomialRingsDef_544 (i : Fin s) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) :=
  rename (polynomialRingsDef_454 (κ := κ) (φ := φ) n i)
def polynomialRingsDef_856 : ArtinGaloisNs1088 p (CombinatoricsGraphNs618 ι κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) := threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
def polynomialRingsDef_1062 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) :=
  fun l => polynomialRingsDef_856 (κ := κ) (φ := φ) (n := n) p (.inl l) - polynomialRingsDef_856 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def PrimeCardStruct2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IsPolynomialRingsLePred62 x g τ γ → (constantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * N → (∀ a, P a ∈ IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ i)) →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
      (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        IsSubmoduleAbsLtPred2 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (polynomialRingsDef_1220 κ x i l : ℝ)) (polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) * N)

def IsMvpolyPolyPrimeLePred2 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      3 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      IsSuppSubsetPred2 p N y' (polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))
          (monomial B 1)) * A)

def IsMvpolyPolyPrimeLePred16 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * artinGaloisDef_1422 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 < N →
      IsSuppSubsetPred2 p N y' (polynomialRingsDef_1168 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + artinGaloisDef_1422 k s)))
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def IsMvpolyPolyPrimeLePred56 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) (IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 : ℝ),
      0 < (i : ℕ) → C ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → IsArtinGaloisEqPred1512 + complex_analytic_eq_lem_248 < N →
      ∃ S : Finset (CombinatoricsGraphNs4 (fun _ : ι => n)), (∀ J ∈ S, deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N ∧
          polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 ∧
          ∀ i' : Fin s, i' < i → polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N)) ∧
        IsSuppSubsetPred2 p N y' (polynomialRingsDef_1168 κ n i) (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, polynomialRingsDef_544 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def MvpolyPolyPrimeStruct12 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) ∧
  ∀ B : CombinatoricsGraphNs4 (fun _ : κ => n), IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) (monomial B 1)) ∈
    IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B)

def IsPolynomialRingsEqPred836 : Prop := PrimeStruct64 → IsLogLePred80 → PrimeCardStruct2 → MvpolyPolyPrimeStruct12 → IsMvpolyPolyPrimeLePred2 → IsMvpolyPolyPrimeLePred16 → IsMvpolyPolyPrimeLePred56 → CoreArithmeticNs2540

end Arithmetic2.ConstantTuple
