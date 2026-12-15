import Proofs.PolynomialRings.PolynomialRingsNs32MatrixLinearLin
import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def MvpolyPolyPrimeStruct16 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι Unit s k) (N : ℝ),
    IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (polynomialRingsDef_1172 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeDef_4 p n k (mvpolyPolyDef_534 p n ρ) τ γ (fun j (_ : Unit) => IsPolynomialRingsExistsPred102 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (sumDef_160 k s (i + 1) * N) →
        IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_194 κ n x i)
          ((∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def WittSubspaceGenNs8 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (complex_analytic_eq_lem_248 : ℝ),
      3 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n)
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1)) * A)

def MatrixLinearNs348 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * artinGaloisDef_1422 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 < N →
      IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl)
        (polynomialRingsDef_1168 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + artinGaloisDef_1422 k s)))
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (X (pl i))) ^ E * A)

def MatrixLinearNs1820 : Prop := PolynomialRingsNs1518 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) (IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 : ℝ),
      0 < (i : ℕ) → C ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → IsArtinGaloisEqPred1512 + complex_analytic_eq_lem_248 < N →
      ∃ S : Finset (CombinatoricsGraphNs4 (fun _ : ι => n)), (∀ J ∈ S, deg_ne_lem p 1 J ≤ 2 * artinGaloisDef_1422 k s * N ∧
          polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 ∧
          ∀ i' : Fin s, i' < i → polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i')) (2 * artinGaloisDef_1422 k s * N)) ∧
        IsMvpolyPolyPrimeExistsPred58 p (absDef_140 ι κ Unit n s) N (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl) (polynomialRingsDef_1168 κ n i) (IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, polynomialRingsDef_544 (κ := κ) (φ := Unit) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (polynomialRingsDef_1062 (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def WittSubspaceNs736 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (X (pl j))) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) ∧
  ∀ B : CombinatoricsGraphNs4 (fun _ : κ => n), IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1)) ∈
    IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p 1 B)

def MatrixLinearNs1130 : Prop := PolynomialRingsNs1518 → IsLogLePred80 → PrimeCardStruct2 → WittSubspaceNs736 → WittSubspaceGenNs8 → MatrixLinearNs348 → MatrixLinearNs1820 → MvpolyPolyPrimeStruct16

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
