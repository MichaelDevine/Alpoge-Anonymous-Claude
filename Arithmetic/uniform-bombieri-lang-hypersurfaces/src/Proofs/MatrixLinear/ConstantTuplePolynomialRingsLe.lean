import Proofs.PolynomialRings.ConstantTuplePolynomialRings244
import Proofs.MatrixLinear.ConstantTupleFinrankSubmodule4
import Proofs.PolynomialRings.ConstantTupleArtinGaloisNs674
import Proofs.PolynomialRings.ConstantTuplePrimeStruct64

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IsPolynomialRingsLePred62 (x : CoreArithmeticNs30 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + polynomialRingsDef_244 k / k ≤ absDef_454 x l ∧ (absDef_454 x l : ℝ) ≤ τ l + polynomialRingsDef_244 k / k + 3 / constantSizeC k) ∧
  (∀ i : Fin s, γ i + 2 * polynomialRingsDef_244 k ≤ polynomialRingsDef_682 x i)

open Classical in
def HeightGap (x : CoreArithmeticNs30 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, polynomialRingsDef_222 k s (i + 1) (polynomialRingsDef_682 x i) + mvpoly_poly_coeff_le_lem_92 k s (i + 1) * polynomialRingsDef_244 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * polynomialRingsDef_214 k s (i + 1) (x.2.2.1 i f) ≤ mvpoly_poly_coeff_le_lem_92 k s (i + 1) * (k : ℝ) ^ 2 / 3)

def ArtinGaloisNs1154 (x : CoreArithmeticNs30 ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  IsPolynomialRingsLePred62 x g τ γ ∧ HeightGap x (fun i f => artinGaloisDef (eval z (u i f)) / J)

def TensorLiouvilleNs68 (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodulePrimeDef_4 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :=
  IsSubmoduleAbsLePred p _ _ 1 k ⊓ IsSubmoduleAbsLePred p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ submoduleAbsDef_20 p _ n k r ⊔ null p _ n k r τ γ U j) * IsSubmoduleAbsLePred p _ _ 1 k
end

def IsLogLePred80 : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  polynomialRingsDef_984 k s s / constantSizeC k < (artinGaloisDef_1422 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < artinGaloisDef_1422 k s ∧ 2 ≤ artinGaloisDef_1422 k s * constantSizeC k ∧
  sumDef_160 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → matrix_linear_eq_of_cont_lem_18 d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) * (k + 1)) + 2 ≤ polynomialRingsDef_244 k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) ^ k + 8) ≤ constantSizeC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k ∧
  (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3)

def CardStruct128 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < constantSizeC k ∧ ∀ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).MatrixLinearNs126

def CardSumStruct16 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (core_arithmetic_eq_lem_9948 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ core_arithmetic_eq_lem_9948 j f ∧ core_arithmetic_eq_lem_9948 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * core_arithmetic_eq_lem_9948 j f) →
    ∃ x : CoreArithmeticNs30 ι φ s k, IsPolynomialRingsLePred62 x g τ γ ∧ HeightGap x (fun i f => core_arithmetic_eq_lem_9948 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ core_arithmetic_eq_lem_9948 i f)

def MvpolyPolyLogStruct6 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → ArtinGaloisNs60 k Q J F →
  artinGaloisDef (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def IsMvpolyPolyCardLePred16 : Prop := MvpolyPolyLogStruct6 → IsLogLePred80 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J →
    IsMvpolyPolyPropPred182 s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ → IsPolynomialRingsLePred62 x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (constantSizeC k : ℝ) ≤ artinGaloisDef (eval z (u i f)) / J) →
    (polynomialRingsDef_1060 ι κ φ n s k x).Val Q J (artinGaloisDef_864 (s := s) (k := k) n z ρ u)

def MvpolyPolyCardStruct10 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → IsMvpolyPolyPropPred182 s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
    ∃ x : CoreArithmeticNs30 ι φ s k, (polynomialRingsDef_1060 ι κ φ n s k x).Val Q J (artinGaloisDef_864 (s := s) (k := k) n z ρ u) ∧ ArtinGaloisNs1154 x J z u g τ γ

def CoreArithmeticNs2540 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ),
    IsPolynomialRingsLePred62 x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (polynomialRingsDef_1172 k s (i + 1) N) → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeDef_4 p n k (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) τ γ
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s), R ∈ IsSubmoduleAbsLePred p _ _ (wittSubspaceDef_564 (IsAbsLePred118 κ i)) (polynomialRingsDef_974 k s (i + 1) * N) →
        R ∈ IsSubmoduleAbsLePred p _ _ 1 (sumDef_160 k s (i + 1) * N) →
        ∃ h : (∏ a, IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N,
          (⟨_, h⟩ : submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_194 κ n x i)

def IsMvpolyPolyPrimeLePred54 : Prop := SchemesCurvesNs34 → PrimeStruct64 → ArtinGaloisNs674 → IsLogLePred80 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (polynomialRingsDef_1060 ι κ φ n s k x).IsPrimeLePred104 p N y' dp →
    ∀ i : Fin s, IsConvexMeasureLePred102 p (absDef_140 ι κ φ n s) N y' (MatrixLinearNs2734 κ n i) (polynomialRingsDef_194 κ n x i) ≤ polynomialRingsDef_984 k s i / constantSizeC k

def IsMvpolyPolyPrimeLePred44 : Prop := SchemesCurvesNs34 → FinrankPrimeStruct20 → PrimeStruct64 → ArtinGaloisNs674 → CoreArithmeticNs2540 → IsMvpolyPolyPrimeLePred54 → IsLogLePred80 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CoreArithmeticNs30 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ) (dp : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → TensorLiouvilleNs68 p n y' (artinGaloisDef_864 (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → HeightGap x dq →
    (polynomialRingsDef_1060 ι κ φ n s k x).IsPrimeLePred104 p N y' dp →
    IsPolynomialRingsLePred62 x g τ γ → IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ

end Arithmetic2.ConstantTuple
