module
public import Proofs.PolynomialRings.CorollariesSumNeZero

@[expose] public section

namespace Corollaries.PolynomialRingsNs524

open AbcStatement MvPolynomial NumberField Height IsDedekindDomain Module

def IsSumNeZeroPred26 {m : ℕ} (x : Fin m → ℚ) : Prop :=
  ∑ i, x i = 1 ∧ ∀ T : Finset (Fin m), T.Nonempty → ∑ i ∈ T, x i ≠ 0

noncomputable def IsPrimeSpectrumIdealNormIdealExistsPred48 {m : ℕ} (y : Fin (m + 1) → ℚ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
    (_ : ∃ b, v.valuation ℚ (∏ c, y c) < v.valuation ℚ (y b) ^ (m + 1)),
    Real.log (Ideal.absNorm v.asIdeal)

def IsLogHeightExistsPred6 {m : ℕ} (s : Set (Fin m → ℚ)) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, IsSumNeZeroPred26 x →
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
      κ * IsPrimeSpectrumIdealNormIdealExistsPred48 (Fin.cons 1 x : Fin (m + 1) → ℚ) + c

noncomputable def abelianHeightsDef_496 {K : Type} [Field K] [CharZero K] {r m : ℕ}
    (D : Fin r → Derivation ℚ K K) (y : Fin m → K) (I : Fin r → Fin m) : K :=
  (Matrix.of fun i k => D k (y (I i)) / y (I i)).det

noncomputable def IsAbsExistsPred276 {K : Type} [Field K] [CharZero K] {ι : Type} (f : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range fun p : ι × ι => f p.1 / f p.2)

def IsMvpolyPolyPropPred226 {m : ℕ} (P : Ideal (MvPolynomial (Fin m) ℚ)) {K : Type} [Field K]
    [CharZero K] (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) : Prop :=
  RingHom.ker ψ = P ∧ ∀ z : K, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b

def IdealPrimeAbsStruct : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (k : Type) [Field k] (ArtinGaloisNs1088 : Type)
    (ev : ArtinGaloisNs1088 → R →+* k) (B : Set ArtinGaloisNs1088 → Prop), B ∅ → (∀ s t, s ⊆ t → B t → B s) →
    (∀ s t, B s → B t → B (s ∪ t)) →
    (∀ P : Ideal R, P.IsPrime → ∃ G ∉ P, B {x | (∀ p ∈ P, ev x p = 0) ∧ ev x G ≠ 0}) →
    B Set.univ

def IsAbelianHeightsEqPred322 : Prop :=
  ∀ (m : ℕ) (s t : Set (Fin m → ℚ)), IsLogHeightExistsPred6 s → IsLogHeightExistsPred6 t → IsLogHeightExistsPred6 (s ∪ t)

def IsSumNeZeroPred38 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), 1 ≤ m → ∑ i, a i = 0 → IsSumNeZeroPred34 a →
    a 0 ≠ 0 ∧ IsSumNeZeroPred26 fun j => -(a j.succ : ℚ) / a 0

def IsLogHeightLogAbsNeZeroPred : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), a 0 ≠ 0 → Finset.univ.gcd a = 1 → ∀ i,
    Real.log |(a i : ℝ)| ≤ logHeight (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ)

def IsLogProdNeZeroPred : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), (∀ i, a i ≠ 0) →
    IsPrimeSpectrumIdealNormIdealExistsPred48 (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ) ≤
      Real.log (naturalRadical (∏ i, a i).natAbs)

def IsMvpolyPolyIdealExistsPred26 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K),
      IsMvpolyPolyPropPred226 P ψ

def IsMvpolyPolyIdealEqPred12 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), IsMvpolyPolyPropPred226 P ψ →
    IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) = ⊤

def IsMvpolyPolyIdealExistsPred122 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), IsMvpolyPolyPropPred226 P ψ →
    ∀ A : Subalgebra ℚ K, A.FG → ∃ G ∉ P, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
      eval x G ≠ 0 → ∃ φ : A →ₐ[ℚ] ℚ, ∀ p (hp : ψ p ∈ A), φ ⟨ψ p, hp⟩ = eval x p

def IsMvpolyPolyIdealExistsPred80 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), IsMvpolyPolyPropPred226 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K), ∃ (num : ι → MvPolynomial (Fin m) ℚ)
      (den : MvPolynomial (Fin m) ℚ), den ∉ P ∧ ∀ i, ψ (num i) = f i * ψ den

def IsProdEqPred14 : Prop :=
  ∀ (Q : Pair) (y : Fin (Q.M + 1) → ℚ), (∀ j, Q.g j = ∏ c, X c) → (∀ j, Q.deg j = Q.M + 1) →
    Nonempty (Fin Q.r) → Q.IsPrimeSpectrumIdealNormIdealLtPred4 y = IsPrimeSpectrumIdealNormIdealExistsPred48 y

def IsProdEqPred8 : Prop :=
  ∀ (Q : Pair), (∀ j, Q.g j = ∏ c, X c) → ∀ w : Fin Q.n → Fin (Q.M + 1),
    Q.IsSumProdExistsPred2 1 0 (Q.matrixDetDef_90 fun i => Q.x (w i))

def IsMvpolyPolyIdealExistsPred16 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), IsMvpolyPolyPropPred226 P ψ → (∀ j, X j ∉ P) →
    ∀ (r : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K))
      (num : (Fin r → Fin m) → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ),
      den ∉ P → (∀ I, ψ (num I) = abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem (fun j => ψ (X j)) I * ψ den) →
      ∀ ε > (0 : ℝ), ∃ G ∉ P, ∃ C : ℝ, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
        eval x G ≠ 0 → logHeight (fun I => eval x (num I)) ≤
          IsPrimeSpectrumIdealNormIdealExistsPred48 (Fin.cons 1 x : Fin (m + 1) → ℚ) +
            ε * logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) + C

def IsAbelianHeightsEqPred262 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyIdealExistsPred16

def IsAbelianHeightsEqPred348 : Prop :=
  IsMvpolyPolyIdealEqPred12 → IsMvpolyPolyIdealExistsPred122 → IsProdEqPred14 → IsProdEqPred8 →
    IsAbelianHeightsEqPred262

def AbelianHeightsStruct58 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (s : Set K), (∀ a ∈ s, D a = 0) →
    ∀ z ∈ IntermediateField.adjoin ℚ s, D z = 0

def AbelianHeightsStruct184 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → FiniteDimensional K (Derivation ℚ K K)

def IsAbelianHeightsEqPred296 : Prop :=
  AbelianHeightsStruct58 → AbelianHeightsStruct184

def LinIndepMatrixDetStruct : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (M : Matrix (Fin m) (Fin r) K), LinearIndependent K M.transpose →
    ∃ I : Fin r → Fin m, (M.submatrix I id).det ≠ 0

def AbelianHeightsStruct148 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → (∀ j, y j ≠ 0) →
    ∃ I : Fin r → Fin m, abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y I ≠ 0 ∧ ∃ del : Basis (Fin r) K (Derivation ℚ K K),
      ∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0

def IsAbelianHeightsEqPred856 : Prop :=
  AbelianHeightsStruct58 → LinIndepMatrixDetStruct → AbelianHeightsStruct148

def AbelianHeightsStruct174 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K) (I : Fin r → Fin m) (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) →
    abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y I ≠ 0 → (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) →
    ∀ k j, del k (y j) / y j = abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y (Function.update I k j) / abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y I

def AbelianHeightsStruct88 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K) (I : Fin r → Fin m)
    (del : Basis (Fin r) K (Derivation ℚ K K)), (∀ j, y j ≠ 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∀ k k', ⁅del k, del k'⁆ = 0

def IsAbelianHeightsExistsPred76 : Prop :=
  ∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L] [Algebra A L]
    [Algebra E L] [IsScalarTower E A L] [IsFractionRing A L] (D : Derivation E A A),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)

def IsAbelianHeightsExistsPred6 : Prop :=
  ∀ (E F L : Type) [Field E] [Field F] [Field L] [CharZero F] [Algebra E F] [Algebra F L]
    [Algebra E L] [IsScalarTower E F L] [FiniteDimensional F L] (D : Derivation E F F),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

def AbelianHeightsStruct124 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → ∀ E : IntermediateField ℚ K,
      ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ e ∈ E, D e = 0

def IsAbelianHeightsEqPred774 : Prop :=
  IsAbelianHeightsExistsPred76 → IsAbelianHeightsExistsPred6 → AbelianHeightsStruct124

def SumStruct168 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) → (∀ k k', ⁅del k, del k'⁆ = 0) →
    ∀ c c' : Fin r → K, (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      (∀ k j, ∑ i, c' i * del i (del k (y j) / y j) = 0) →
      ∀ k j, ∑ i, (∑ i', c' i' * del i' (c i)) * del i (del k (y j) / y j) = 0

def SubmoduleSumStruct2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (del : Fin r → Derivation ℚ K K)
    (W : Submodule K (Fin r → K)), W ≠ ⊥ →
    (∀ c ∈ W, ∀ c' ∈ W, (fun i => ∑ i', c' i' * del i' (c i)) ∈ W) →
    ∃ c ∈ W, (∃ k, c k = 1) ∧ ∀ i, ∑ i', c i' * del i' (c i) = 0

def SumStruct68 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m : ℕ) (w z : Fin m → K),
    (∀ t : ℕ, 1 ≤ t → ∑ j, w j ^ t * z j = 0) →
    ∀ v : K, v ≠ 0 → ∑ j ∈ Finset.univ.filter (fun j => w j = v), z j = 0

def SumStruct70 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K) (I : Fin r → Fin m), (∀ j, y j ≠ 0) →
    (∀ k k', ⁅del k, del k'⁆ = 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∑ j, y j = 1 →
    ∀ c : Fin r → K, c ≠ 0 → (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      ∃ T : Finset (Fin m), T.Nonempty ∧ ∑ j ∈ T, y j = 0

def IsAbelianHeightsEqPred474 : Prop :=
  SumStruct168 → SubmoduleSumStruct2 → SumStruct68 → SumStruct70

def SumStruct72 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → ∑ j, y j = 1 →
    (∀ T : Finset (Fin m), T.Nonempty → ∑ j ∈ T, y j ≠ 0) →
    (∃ I, abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y I ≠ 0) ∧ Algebra.IsAlgebraic (IsAbsExistsPred276 (abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem y)) K

def IsAbelianHeightsEqPred882 : Prop :=
  AbelianHeightsStruct148 → AbelianHeightsStruct174 → AbelianHeightsStruct88 → AbelianHeightsStruct124 → SumStruct70 →
    SumStruct72

def MvpolyPolySumStruct6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι),
    f i₀ ≠ 0 → Algebra.IsAlgebraic (IsAbsExistsPred276 f) K → ∀ z : K,
      ∃ (e d : ℕ) (A : Fin (d + 1) → MvPolynomial ι ℚ), (∀ t, (A t).IsHomogeneous e) ∧
        ∑ t, aeval f (A t) * z ^ (t : ℕ) = 0 ∧ aeval f (A (Fin.last d)) ≠ 0

def IsLogHeightSumNeZeroPred : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ) (z : ℚ), c (Fin.last d) ≠ 0 →
    ∑ t, c t * z ^ (t : ℕ) = 0 → logHeight₁ z ≤ logHeight c

def IsLogHeightSumLePred : Prop :=
  ∀ (m : ℕ) (x : Fin m → ℚ),
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤ ∑ j, logHeight₁ (x j)

def CoreArithmeticNs166 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), IsMvpolyPolyPropPred226 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι), f i₀ ≠ 0 →
      Algebra.IsAlgebraic (IsAbsExistsPred276 f) K →
      ∀ (num : ι → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ), den ∉ P →
        (∀ i, ψ (num i) = f i * ψ den) → ∃ (e : ℕ) (C : ℝ), ∃ G ∉ P, ∀ x : Fin m → ℚ,
          (∀ p ∈ P, eval x p = 0) → eval x G ≠ 0 →
            logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
              e * logHeight (fun i => eval x (num i)) + C

def WittSubspaceValuesNs4 : Prop := MvpolyPolySumStruct6 → IsLogHeightSumNeZeroPred → IsLogHeightSumLePred → CoreArithmeticNs166

def CombinatoricsGraphNs368 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ G ∉ P, IsLogHeightExistsPred6 {x | (∀ p ∈ P, eval x p = 0) ∧ eval x G ≠ 0}

def IsAbelianHeightsEqPred890 : Prop := IsAbelianHeightsExistsPred142 → CombinatoricsGraphNs368

def IsAbelianHeightsEqPred494 : Prop :=
  IsMvpolyPolyIdealExistsPred26 → IsMvpolyPolyIdealEqPred12 → AbelianHeightsStruct184 →
    SumStruct72 → IsMvpolyPolyIdealExistsPred80 → IsAbelianHeightsEqPred262 → CoreArithmeticNs166 → IsAbelianHeightsEqPred890

def IsAbelianHeightsEqPred178 : Prop :=
  IdealPrimeAbsStruct → IsAbelianHeightsEqPred322 → IsSumNeZeroPred38 → IsLogHeightLogAbsNeZeroPred → IsLogProdNeZeroPred →
    IsAbelianHeightsEqPred890 → IsPolynomialRingsEqPred1262

end Corollaries.PolynomialRingsNs524
