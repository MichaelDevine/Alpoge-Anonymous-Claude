import Proofs.WittSubspace.WittSubspaceNs696WittWittTeichmullerCoeff
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittMvpolyPolyDef_20 {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (CoreArithmeticNs16 K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y
      b (IsMatrixLinearLtPred40 j i)))

def mvpolyPolyWittDef_10 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1))) :
    ArtinGaloisNs1088 p (Fin N) (MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : CoreArithmeticNs16 K (fun _ : ι => m + 1) →+* _) (threeSiteGhzOrWittVar p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def matrixLinearDef_412 (v : ConvexMeasureNs106 fun _ : Fin 2 => m + 1) : ConvexMeasureNs106 fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def matrixLinearDef_774 (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def IsPrimeSpectrumIdealNormIdealExistsPred30 (a : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (matrixLinearDef_774 m j₁ j₂ p) a

variable (K : Type) [Field K]

def mvpolyPolyDef_1166 :
    CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def coeffDef_86 (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (P : CoreArithmeticNs16 K fun _ : Fin N => m +
    1) : CoreArithmeticNs16 K fun _ : Fin 2 => m + 1 :=
  (mvpolyPolyDef_1166 m j₁ j₂ K P).coeff b
end Two

def IsWittSubmodulePrimeMemPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ) (PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K
        fun _ : ι => m + 1)),
    Q ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittDef_18 p K m N y a) Q ∈
        PolynomialRingsNs1822) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (CoreArithmeticNs16 K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (mvpolyPolyWittDef_10 p K σ m N y a) Q).coeff β ∈
    PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (c * γ)

def IsPrimeInjLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (wittMvpolyPolyDef_20 p K m y j)) ∧
    (∀ j, IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j) = ((wittMvpolyPolyDef_20 p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1),
      (∀ b, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i) = if i = j then wittMvpolyPolyDef_20 p K
          m y j₁ else 0) ∧
      (∑ b, c b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittMvpolyPolyDef_20 p K m y j).coeff 0

def IsWittMvpolyPolyNePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b ≤ IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : ArtinGaloisNs1088 p (Fin N) (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (coeffDef_86 m j₁ j₂ K b P))


def IsPrimeSuppNePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : CoreArithmeticNs16 K fun _ : Fin N => m + 1,
    (∀ (b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ submoduleAbsDef_16 p (fun _ : Fin N => m + 1) K 1 γ →
      coeffDef_86 m j₁ j₂ K b P ∈
        submoduleAbsDef_16 p (fun _ : Fin 2 => m + 1) K 1 (γ - (IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : CombinatoricsGraphNs4 fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b ≤ IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p
          a) ∧ coeffDef_86 m j₁ j₂ K b P ≠ 0)

end ExplicitBounds.WittSubspaceNs696
