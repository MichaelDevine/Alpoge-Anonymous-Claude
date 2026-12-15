module
public import Proofs.WittSubspace.CoreArithmeticNs462WittSubspace544
public import Proofs.ArtinGalois.CurvesFinrankNcardStruct2
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsRootsNs
  Arithmetic2.AbelianHeightsNs152 Corollaries.CoreArithmeticNs1128 Corollaries.Curves Corollaries.CoreArithmeticNs462

def IsMvpolyPolyNatDegExistsPred8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def PolynomialRingsNs1882 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ IsMvpolyPolyNatDegExistsPred8 I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def Sized2 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def MatrixLinearNs134 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def CoreArithmeticNs198 {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), MatrixLinearNs134 I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def IsMvpolyPolyIdealExistsPred110 : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', Sized2 n h f) ∧ CoreArithmeticNs198 I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → MatrixLinearNs134 I' x

variable (G : ℕ → ℕ)

def CombinatoricsGraphNs612 : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, Sized2 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, Sized2 g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', Sized2 (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, MatrixLinearNs134 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          MatrixLinearNs134 I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → MatrixLinearNs134 I' u → ∃ t, MatrixLinearNs134 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def FinrankCoeffTotDegStruct (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def CombinatoricsGraphNs908 : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, Sized2 g h f) → (∃ u : σ → AlgebraicClosure ℚ, MatrixLinearNs134 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), FinrankCoeffTotDegStruct (G g) (G g * (1 + h)) F ∧ MatrixLinearNs134 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def IsCardNatDegAbsExistsPred2 (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def IsMatrixLinearEqPred1534 (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def PolynomialRingsNs2188 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → DegreeLe P n →
  IsMatrixLinearEqPred1534 P J T → IsCardNatDegAbsExistsPred2 G n J T

def IsMvpolyPolyAbsLePred : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, Sized2 n h f) → CoreArithmeticNs198 I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ MatrixLinearNs134 I x) →
    IsCardNatDegAbsExistsPred2 G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def ArtinGaloisSpreadNs8 (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def value_2 (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def IsCardCoeffNatDegExistsPred (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  ArtinGaloisSpreadNs8 S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (value_2 A B z - α) * (value_2 A B z - β) * r.eval (value_2 A B z) = p.eval (value_2 A B z)

def IsInjCardProdExistsPred (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  ArtinGaloisSpreadNs8 S d n A B ∧ ArtinGaloisSpreadNs8 S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ value_2 A' B z ^ 2 = ∏ a, (value_2 A B z - e a)
end Data

def IsNatDegExistsPred2 (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def IsAbelianHeightsIffPred2 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def IsDerivCoeffEqZeroPred (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def PolynomialRingsNs486 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  IsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    MatrixLinearNs232 ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, IsDerivCoeffEqZeroPred ι x y x₀ y₀

def ArtinGaloisNs2918 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → IsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    MatrixLinearNs232 ℚ K → IsDerivCoeffEqZeroPred ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + genus ℚ K ∧
      ∀ f ∈ V, IsAbelianHeightsIffPred2 ι j f

def ArtinGaloisNs1942 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), MatrixLinearNs232 ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, IsAbelianHeightsIffPred2 ι j f) →
    (∃ s, IsAbelianHeightsIffPred2 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), IsAbelianHeightsIffPred2 ι 2 u ∧ IsAbelianHeightsIffPred2 ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def MatrixLinearNs638 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  IsModel P x y → MatrixLinearNs232 ℚ K → DegreeLe P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      ArtinGaloisSpreadNs8 (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def AbelianHeightsStruct150 (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → IsModel P x y → MatrixLinearNs232 ℚ K → DegreeLe P n → IsDerivCoeffEqZeroPred ι x y x₀ y₀ →
      IsMatrixLinearEqPred1534 P J T → Q K ι → IsNatDegExistsPred2 P ((n + 2) ^ 4) ∨
        IsCardCoeffNatDegExistsPred (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          IsInjCardProdExistsPred (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def IsCoreArithmeticEqPred2968 : Prop := MatrixLinearNs638 → AbelianHeightsStruct150 fun _ _ _ ι => ∃ s, IsAbelianHeightsIffPred2 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def CombinatoricsGraphNs138 : Prop := MatrixLinearNs638 → AbelianHeightsStruct150 fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), IsAbelianHeightsIffPred2 ι 2 u ∧
  IsAbelianHeightsIffPred2 ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def CombinatoricsGraphNs74 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      FinrankCoeffTotDegStruct (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def AbelianHeightsNs484 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  DegreeLe P n → IsMatrixLinearEqPred1534 P J T → IsNatDegExistsPred2 P n → IsCardNatDegAbsExistsPred2 G n J T

def CoreArithmeticNs3862 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def IsPrimeSpectrumAbsExistsPred {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, valPrimeSpectrumDef_6 v (z j) ≠ 0}

def WittSubspaceNs98 : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → FinrankCoeffTotDegStruct n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → IsInjEqPred ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    prodDef_158 ρ x₀ ≠ 0 → (∀ x ∈ X, prodDef_158 ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - InjMvpolyPolyStruct ρ a)) → G g < X.card → ∃ x ∈ X, logHeightDef_10 ρ x - log θ ≤
        sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀ ∪ IsPrimeSpectrumAbsExistsPred z)) + (n + 4) ^ 3 * J / g + G g

def ConvexMeasureNs20 : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def IsLogHeightCardNeZeroPred : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → FinrankCoeffTotDegStruct n J L → 1 ≤ J → IsInjEqPred ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, prodDef_158 ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀ ∪ IsPrimeSpectrumAbsExistsPred z)) ≤ logHeightDef_10 ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def CombinatoricsGraphNs292 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → DegreeLe P n → IsMatrixLinearEqPred1534 P J T → FinrankCoeffTotDegStruct n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure WittSubspaceNs1034 : Prop where
  thin : IsMvpolyPolyIdealExistsPred110
  combinatorics_graph_eq_lem_238 : ∀ G G', Lift G G' → CombinatoricsGraphNs612 G'
  combinatorics_graph_prop_lem_1260 : ∀ G G', CoreArithmeticNs78 1 G G' → DiscrFinrankLogStruct6 G → CombinatoricsGraphNs612 G → CombinatoricsGraphNs908 G'
  branch : PolynomialRingsNs486
  combinatoricsGraphDef_72 : ArtinGaloisNs2778 → FinrankSubmoduleStruct4 → ArtinGaloisNs2918
  artin_galois_exists_lem_316 : ArtinGaloisNs1942
  fraction : ArtinGaloisNs2778 → MatrixLinearNs638
  val_fld_1730 : IsCoreArithmeticEqPred2968
  val_fld_232 : CombinatoricsGraphNs138
  combinatorics_graph_eq_lem_3346 : ∀ G G', Lift G G' → CombinatoricsGraphNs908 G → CombinatoricsGraphNs74 G' IsCardCoeffNatDegExistsPred
  combinatorics_graph_eq_lem_5866 : ∀ G G', Lift G G' → CombinatoricsGraphNs908 G → CombinatoricsGraphNs74 G' IsInjCardProdExistsPred
  polynomial : ∀ G G', Lift G G' → CombinatoricsGraphNs908 G → AbelianHeightsNs484 G'
  common : CoreArithmeticNs3862
  cell : InfPlaceFinPlaceLogHeightStruct2 → ∀ G, IsWittSubspaceLePred134 G → WittSubspaceNs98 G
  cells : ConvexMeasureNs20
  lineCount : ConvexMeasureNs20 → ∀ G G', Lift G G' → DiscrFinrankLogStruct6 G → WittSubspaceNs98 G → IsLogHeightCardNeZeroPred G'
  combinatoricsGraphDef_488 : CoreArithmeticNs3862 → ∀ G G', Lift G G' → IsLogHeightCardNeZeroPred G → CombinatoricsGraphNs292 G' IsCardCoeffNatDegExistsPred
  prop_fld_1212 : CoreArithmeticNs3862 → FinrankStruct154 → ∀ G G', Lift G G' → IsLogHeightCardNeZeroPred G → CombinatoricsGraphNs292 G' IsInjCardProdExistsPred
  CombinatoricsGraphNs350 : PolynomialRingsNs486 → ArtinGaloisNs2918 → ArtinGaloisNs1942 → MatrixLinearNs638 → IsCoreArithmeticEqPred2968 → CombinatoricsGraphNs138 → CoreArithmeticNs3862 →
    ∀ G G', Lift G G' → IsFinrankNcardAbsEqZeroPred G → CombinatoricsGraphNs74 G IsCardCoeffNatDegExistsPred → CombinatoricsGraphNs74 G IsInjCardProdExistsPred → AbelianHeightsNs484 G →
      CombinatoricsGraphNs292 G IsCardCoeffNatDegExistsPred → CombinatoricsGraphNs292 G IsInjCardProdExistsPred → PolynomialRingsNs2188 G'
  space : ∀ G G', CoreArithmeticNs78 1 G G' → CombinatoricsGraphNs612 G → PolynomialRingsNs2188 G → IsMvpolyPolyAbsLePred G'
  top : IsMvpolyPolyIdealExistsPred110 → ∀ G G', Lift G G' → IsMvpolyPolyAbsLePred G → PolynomialRingsNs1882 G'

theorem WittSubspaceNs1034.polynomialRingsDef_430 (s : WittSubspaceNs1034) (reduced : ArtinGaloisNs2778) (schemes_curves_prop_lem_330 : FinrankSubmoduleStruct4) (wittSubspaceDef_676 : InfPlaceFinPlaceLogHeightStruct2)
    (meet : FinrankStruct154) (facts : CombinatoricsGraphNs374) {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (fibre : CoreArithmeticNs3494 G IsWittSubspaceLePred134)
    (high : CoreArithmeticNs3494 G IsFinrankNcardAbsEqZeroPred) : CoreArithmeticNs3494 (jump^[6] G) PolynomialRingsNs1882 := by
  have up : ∀ i {G'}, (∀ b, jump^[i + 1] G b ≤ G' b) → CoreArithmeticNs78 1 (jump^[i] G) G' := fun i _ hG =>
    ⟨h.abs_le_lem_2052 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump]; exact hG b⟩
  have le : ∀ i j b, jump^[i] G b ≤ jump^[i + j] G b := h.core_arithmetic_le_lem_2706
  have f₁ : CoreArithmeticNs3494 (jump^[1] G) DiscrFinrankLogStruct6 := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : CoreArithmeticNs3494 (jump^[1] G) CombinatoricsGraphNs612 := fun _ hG => s.combinatorics_graph_eq_lem_238 _ _ (up 0 hG).lift
  have z₂ : CombinatoricsGraphNs908 (jump^[2] G) := s.combinatorics_graph_prop_lem_1260 _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : IsLogHeightCardNeZeroPred (jump^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell wittSubspaceDef_676 _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : PolynomialRingsNs2188 (jump^[4] G) := s.CombinatoricsGraphNs350 s.branch (s.combinatoricsGraphDef_72 reduced schemes_curves_prop_lem_330) s.artin_galois_exists_lem_316 (s.fraction reduced)
    s.val_fld_1730 s.val_fld_232 s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.combinatorics_graph_eq_lem_3346 _ _ u₃ z₂)
    (s.combinatorics_graph_eq_lem_5866 _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.combinatoricsGraphDef_488 s.common _ _ u₃ l₂)
    (s.prop_fld_1212 s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end Corollaries.CombinatoricsGraphNs610
