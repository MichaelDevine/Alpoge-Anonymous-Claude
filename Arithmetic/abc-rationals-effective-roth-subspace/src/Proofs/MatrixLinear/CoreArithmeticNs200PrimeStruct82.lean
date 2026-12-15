import Proofs.PolynomialRings.CoreArithmeticNs200PolynomialRings1178

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def PrimeStruct82 : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) (wittSubspaceDef_564 T) θ ≤
    submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y') (wittSubspaceDef_564 T') θ

def WittSubspaceNs738 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic2.ConstantTuple.mvpolyPolyDef_666 d n M) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def IsSubmodulePrimeEqPred (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodulePrimeDef_2 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) :
        Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ Arithmetic2.submoduleAbsDef_20 p _ n k r ⊔ Arithmetic2.null p _ n k r τ γ U j) * IsSubmoduleAbsLePred p
        _ _ 1 k

end

def MvpolyPolyLogStruct4 : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → Arithmetic2.ArtinGaloisNs60 k Q J F →
  Arithmetic2.artinGaloisDef (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def IsMatrixLinearPropPred92 (y : PointBounds ι s (wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ)
    (w : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 (PolynomialRingsNs2322 ι κ φ s) (PointBounds ι s (wittSubspaceDef_388 ι n s k))))
    (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ submoduleDef_258 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N,
      (⟨Q, h⟩ : submoduleDef_258 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p _ N y w

variable (n) in
def matrixLinearDef_152 (i : Fin s) (v : ConvexMeasureNs106 (fun _ : ι => n)) : ConvexMeasureNs106 (primeDef_182 ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def matrixLinearDef_74 (i : Fin s) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
    (primeDef_182 ι κ φ n s) :=
  rename (matrixLinearDef_152 (κ := κ) (φ := φ) n i)

def matrixLinearDef_824 : ArtinGaloisNs1088 p (PolynomialRingsNs2322 ι κ φ s) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) :=
    threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)

def matrixLinearDef_386 (i : Fin s) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) :=
  fun l => matrixLinearDef_824 (κ := κ) (φ := φ) (n := n) p (.inl l) -
      matrixLinearDef_824 (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def IsMvpolyPolyPrimeLePred52 : Prop := PrimeStruct82 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        IsSubmodulePrimeEqPred p n y' (matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s))
        (complex_analytic_eq_lem_248 : ℝ),
      3 * polynomialRingsDef_56 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i ⊓ mvpolyPolyAbsDef_40 κ n)
          (primeDef_264 (κ := κ) (φ := φ) (s := s) p n
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
            (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))
          (monomial B 1)) * A)

def IsMvpolyPolyPrimeLePred42 : Prop := PrimeStruct82 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        IsSubmodulePrimeEqPred p n y' (matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * polynomialRingsDef_56 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 < N →
      IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + polynomialRingsDef_56 k s)))
        (primeDef_264 (κ := κ) (φ := φ) (s := s) p n
            (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def IsMvpolyPolyPrimeLePred32 : Prop := PrimeStruct82 →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds ι s (wittSubspaceDef_388 ι n s k) → PolynomialRingsNs2322 ι κ φ s → ℤ),
        IsSubmodulePrimeEqPred p n y' (matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n))
        (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) (IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 : ℝ),
      0 < (i : ℕ) → C ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → IsArtinGaloisEqPred1512 + complex_analytic_eq_lem_248 < N →
      ∃ S : Finset (CombinatoricsGraphNs4 (fun _ : ι => n)), (∀ J ∈ S, deg_ne_lem p 1 J ≤ 2 * polynomialRingsDef_56 k s * N ∧
          matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 ∧
          ∀ i' : Fin s, i' < i → matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred146 κ i')) (2 * polynomialRingsDef_56 k s * N)) ∧
        IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i) (primeDef_264 (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def IsMvpolyPolyPrimeLePred : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, primeDef_264 (κ := κ) (φ := φ) (s := s) p n
      (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      IsSubmoduleAbsLePred p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) ∧
  ∀ B : CombinatoricsGraphNs4 (fun _ : κ => n), primeDef_264 (κ := κ) (φ := φ) (s := s) p n
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
          (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) (monomial B 1)) ∈
    IsSubmoduleAbsLePred p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B)

end ExplicitBounds.CoreArithmeticNs200
