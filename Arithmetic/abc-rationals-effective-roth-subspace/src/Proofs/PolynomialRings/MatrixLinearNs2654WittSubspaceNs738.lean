import Proofs.PolynomialRings.MatrixLinearNs2654PolynomialRingsNs10
import Proofs.PolynomialRings.PolynomialRingsNs2296AbsMvpolyPoly

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open Arithmetic2.E

variable [PolynomialRingsNs10]

def WittSubspaceNs738 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], PolynomialRingsNs10.measurableDef_6 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ PolynomialRingsNs10.measurableDef_6 d n M) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

def IsMvpolyPolyPrimeLePred52 : Prop := CoreArithmeticNs200.PrimeStruct82 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    CoreArithmeticNs200.IsSubmodulePrimeEqPred p n y' (CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4
        (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      3 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      CoreArithmeticNs200.IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i ⊓ CoreArithmeticNs200.mvpolyPolyAbsDef_40 κ n) (CoreArithmeticNs200.primeDef_264
          (κ := κ) (φ := φ) (s := s) p n
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n)
            (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))
          (monomial B 1)) * A)

def IsMvpolyPolyPrimeLePred42 : Prop := CoreArithmeticNs200.PrimeStruct82 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    CoreArithmeticNs200.IsSubmodulePrimeEqPred p n y' (CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s))
        (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * CoreArithmeticNs200.polynomialRingsDef_56 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 <
          N →
      CoreArithmeticNs200.IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + CoreArithmeticNs200.polynomialRingsDef_56 k s)))
        (CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def IsMvpolyPolyPrimeLePred32 : Prop := CoreArithmeticNs200.PrimeStruct82 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ),
    CoreArithmeticNs200.IsSubmodulePrimeEqPred p n y' (CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
        (CoreArithmeticNs200.primeDef_182 ι κ φ n s)) (IsArtinGaloisEqPred1512 complex_analytic_eq_lem_248 : ℝ),
      0 < (i : ℕ) → C ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → IsArtinGaloisEqPred1512 + complex_analytic_eq_lem_248 < N →
      ∃ S : Finset (CombinatoricsGraphNs4 (fun _ : ι => n)), (∀ J ∈ S, deg_ne_lem p 1 J ≤ 2 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N ∧
          CoreArithmeticNs200.matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun _ : ι => n) (CoreArithmeticNs200.matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ IsSubmoduleAbsLePred p _ _ 1 IsArtinGaloisEqPred1512 ∧
          ∀ i' : Fin s, i' < i → CoreArithmeticNs200.matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p)
              J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun _ : ι => n) (CoreArithmeticNs200.matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (CoreArithmeticNs200.IsAbsLePred146 κ i')) (2 * CoreArithmeticNs200.polynomialRingsDef_56 k s * N)) ∧
        CoreArithmeticNs200.IsMatrixLinearPropPred92 p N y' (polynomialRingsDef_216 κ n i) (CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, CoreArithmeticNs200.matrixLinearDef_74 (κ := κ) (φ := φ) p i (D p (MatrixLinearNs370.AlgClosureLoc6 p) J C) *
            ev (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun _ : ι => n) (CoreArithmeticNs200.matrixLinearDef_386 (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IsPolynomialRingsLePred162 (x : PolynomialRingsStruct64 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + CoreArithmeticNs200.polynomialRingsDef_1178 k / k ≤ absDef_326 x l ∧ (absDef_326 x l : ℝ) ≤ τ l +
      CoreArithmeticNs200.polynomialRingsDef_1178 k / k + 3 / PolynomialRingsNs10.sz k) ∧
  (∀ i : Fin s, γ i + 2 * CoreArithmeticNs200.polynomialRingsDef_1178 k ≤ polynomialRingsDef_1094 x i)

open Classical in
def IsSumLePred82 (x : PolynomialRingsStruct64 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, CoreArithmeticNs200.polynomialRingsDef_110 k s (i + 1) (polynomialRingsDef_1094 x i) + CoreArithmeticNs200.polynomialRingsDef_958 k s (i + 1) *
      CoreArithmeticNs200.polynomialRingsDef_1178 k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * CoreArithmeticNs200.polynomialRingsDef_986 k s (i + 1) (x.2.2.1 i f) ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def CardStruct18 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      IsMatrixExpNormExistsPred10 ι κ φ n s k →
  k < PolynomialRingsNs10.sz k ∧ ∀ x : PolynomialRingsStruct64 ι φ s k, (polynomialRingsDef_602 ι κ φ n s k x).MatrixLinearNs126

def CardSumStruct10 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (core_arithmetic_eq_lem_9948 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ core_arithmetic_eq_lem_9948 j f ∧ core_arithmetic_eq_lem_9948 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * core_arithmetic_eq_lem_9948 j f) →
    ∃ x : PolynomialRingsStruct64 ι φ s k, IsPolynomialRingsLePred162 x g τ γ ∧ IsSumLePred82 x (fun i f => core_arithmetic_eq_lem_9948 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ core_arithmetic_eq_lem_9948 i f)

def MvpolyPolyPrimeStruct2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      IsMatrixExpNormExistsPred10 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PolynomialRingsStruct64 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs200.PointBounds ι s (CoreArithmeticNs200.wittSubspaceDef_388 ι n s k) → CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ),
    IsPolynomialRingsLePred162 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreArithmeticNs200.IsSubmodulePrimeEqPred p n y'
        (CoreArithmeticNs200.matrixDef_224 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (CoreArithmeticNs200.polynomialRingsDef_46 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ CoreArithmeticNs200.submodulePrimeDef_2 p n k
          (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) τ γ
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564
          (CoreArithmeticNs200.IsAbsLePred146 κ i)) (CoreArithmeticNs200.polynomialRingsDef_1194 k s
          (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (CoreArithmeticNs200.sumDef_214 k s (i + 1) * N) →
        ∃ h : (∏ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDef_258 p
            (CoreArithmeticNs200.primeDef_182 ι κ φ n s)
            (MatrixLinearNs370.AlgClosureLoc6 p) N,
          (⟨_, h⟩ : submoduleDef_258 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p
              (CoreArithmeticNs200.primeDef_182 ι κ φ n s) N y'
              (polynomialRingsDef_1240 κ n x i)

def PrimeCardStruct : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : PolynomialRingsStruct64 ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    IsPolynomialRingsLePred162 x g τ γ → (PolynomialRingsNs10.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s (i + 1) * N → (∀ a, P a ∈ IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ i)) →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564
        (CoreArithmeticNs200.IsAbsLePred146 κ i)) (CoreArithmeticNs200.polynomialRingsDef_1194 k s
        (i + 1) * N) →
      (∏ a, CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        IsSubmoduleAbsLtPred2 p (CoreArithmeticNs200.primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
                (fun l => (polynomialRingsDef_628 κ x i l : ℝ)) (CoreArithmeticNs200.polynomialRingsDef_110 k s
                (i + 1) (polynomialRingsDef_1094 x i) * N)

def IsPolynomialRingsEqPred984 : Prop := CoreArithmeticNs200.PrimeStruct82 → PrimeCardStruct →
    CoreArithmeticNs200.IsMvpolyPolyPrimeLePred → IsMvpolyPolyPrimeLePred52 →
    IsMvpolyPolyPrimeLePred42 → IsMvpolyPolyPrimeLePred32 → MvpolyPolyPrimeStruct2

def PolynomialRingsStruct200 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : PolynomialRingsStruct64 ι φ s k), 1 ≤ k →
  ∀ l, (polynomialRingsDef_602 ι κ φ n s k x).τ l ≤ 1

def IsMvpolyPolyCardLePred18 : Prop := CoreArithmeticNs200.MvpolyPolyLogStruct4 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      IsMatrixExpNormExistsPred10 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : PolynomialRingsStruct64 ι φ s k),
    (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ artinGaloisDef (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) * (artinGaloisDef
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, ArtinGaloisNs60 k ((Q + 1) * PolynomialRingsNs10.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        IsPolynomialRingsLePred162 x g τ γ →
    CoprimeLogStruct (polynomialRingsDef_602 ι κ φ n s k x) Q J q (PolynomialRingsNs2296.IsAbsMvpolyPolyLePred (s := s) (k := k) n y w
        ρ pl) (PolynomialRingsNs2296.IsAbsLePred94 (s := s) (k :=
        k) n e pl)

end ExplicitBounds.MatrixLinearNs2654
