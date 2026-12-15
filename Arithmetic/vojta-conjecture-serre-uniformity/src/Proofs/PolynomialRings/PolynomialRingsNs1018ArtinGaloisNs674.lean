import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsNs10
import Proofs.PolynomialRings.WittSubspaceNs908AbsMvpolyPoly

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
open Arithmetic2.E Arithmetic2.E.WittSubspaceNs908

variable [PolynomialRingsNs10]

def ArtinGaloisNs674 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], PolynomialRingsNs10.measurableDef_6 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ PolynomialRingsNs10.measurableDef_6 d n M) →
        Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

def IsMvpolyPolyPrimeLePred2 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      3 * artinGaloisDef_1422 k s * N < deg_ne_lem p 1 B → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * deg_ne_lem p 1 B + complex_analytic_eq_lem_248 < N →
      IsSuppSubsetPred2 p N y' (polynomialRingsDef_1168 κ n i ⊓ absDef_304 κ n) (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))
          (monomial B 1)) * A)

def IsMvpolyPolyPrimeLePred16 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) (complex_analytic_eq_lem_248 : ℝ),
      0 ≤ gg → (gg + 3 * artinGaloisDef_1422 k s) * N < E → A ∈ IsSubmoduleAbsLePred p _ _ 1 complex_analytic_eq_lem_248 → k * (E : ℝ) + complex_analytic_eq_lem_248 < N →
      IsSuppSubsetPred2 p N y' (polynomialRingsDef_1168 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + artinGaloisDef_1422 k s)))
        (IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def IsMvpolyPolyPrimeLePred56 : Prop := PrimeStruct64 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ),
    TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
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


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IsPolynomialRingsLePred62 (x : CoreArithmeticNs30 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + polynomialRingsDef_244 k / k ≤ absDef_454 x l ∧ (absDef_454 x l : ℝ) ≤ τ l + polynomialRingsDef_244 k / k + 3 / PolynomialRingsNs10.sz k) ∧
  (∀ i : Fin s, γ i + 2 * polynomialRingsDef_244 k ≤ polynomialRingsDef_682 x i)

open Classical in
def HeightGap (x : CoreArithmeticNs30 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) + mvpoly_poly_coeff_le_lem_92 k s (i + 1) * polynomialRingsDef_244 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def CardStruct128 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  k < PolynomialRingsNs10.sz k ∧ ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126

def CardSumStruct16 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (core_arithmetic_eq_lem_9948 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ core_arithmetic_eq_lem_9948 j f ∧ core_arithmetic_eq_lem_9948 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * core_arithmetic_eq_lem_9948 j f) →
    ∃ x : CoreArithmeticNs30 ι φ s k, IsPolynomialRingsLePred62 x g τ γ ∧ HeightGap x (fun i f => core_arithmetic_eq_lem_9948 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ core_arithmetic_eq_lem_9948 i f)

def CoreArithmeticNs2540 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ),
    IsPolynomialRingsLePred62 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (polynomialRingsDef_1172 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeDef_4 p n k (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) τ γ
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (sumDef_160 k s (i + 1) * N) →
        ∃ h : (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N,
          (⟨_, h⟩ : submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_194 κ n x i)

def IsMvpolyPolyPrimeLePred54 : Prop := SchemesCurvesNs34 → PrimeStruct64 → ArtinGaloisNs674 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (polynomialRingsDef_1060 ι κ φ n s k x).IsPrimeLePred104 p N y' dp →
    ∀ i : Fin s, IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) ≤ polynomialRingsDef_984 k s i / PolynomialRingsNs10.sz k

def IsMvpolyPolyPrimeLePred44 : Prop := SchemesCurvesNs34 → FinrankPrimeStruct20 → PrimeStruct64 → ArtinGaloisNs674 → CoreArithmeticNs2540 → IsMvpolyPolyPrimeLePred54 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    PolynomialRingsNs10.sz k < p → (PolynomialRingsNs10.sz k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (polynomialRingsDef_1060 ι κ φ n s k x).IsPrimeLePred104 p N y' dp →
    IsPolynomialRingsLePred62 x g τ γ → IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ

def PrimeCardStruct2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IsPolynomialRingsLePred62 x g τ γ → (PolynomialRingsNs10.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * N → (∀ a, P a ∈ IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ i)) →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
      (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        IsSubmoduleAbsLtPred2 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (fun l => (polynomialRingsDef_1220 κ x i l : ℝ)) (polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) * N)

def IsPolynomialRingsEqPred836 : Prop := PrimeStruct64 → PrimeCardStruct2 → MvpolyPolyPrimeStruct12 → IsMvpolyPolyPrimeLePred2 → IsMvpolyPolyPrimeLePred16 → IsMvpolyPolyPrimeLePred56 → CoreArithmeticNs2540

def PolynomialRingsStruct70 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CoreArithmeticNs30 ι φ s k), 1 ≤ k →
  ∀ l, (polynomialRingsDef_1060 ι κ φ n s k x).τ l ≤ 1

def IsMvpolyPolyCardLePred24 : Prop := MvpolyPolyLogStruct6 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CoreArithmeticNs30 ι φ s k),
    (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ artinGaloisDef (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) * (artinGaloisDef (y l) - e l * Real.log q) ≤ J) →
    (∀ i, ArtinGaloisNs60 k ((Q + 1) * PolynomialRingsNs10.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → IsPolynomialRingsLePred62 x g τ γ →
    CoprimeLogStruct (polynomialRingsDef_1060 ι κ φ n s k x) Q J q (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl) (IsAbsPropPred30 (s := s) (k := k) n e pl)

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
