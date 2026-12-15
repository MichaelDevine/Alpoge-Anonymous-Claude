module
public import Proofs.MatrixLinear.Subspace2MatrixLinearNs966
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittTeichmullerCoeffDef_2 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittTeichmullerCoeffDef_8 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def IsWittTeichmullerPrimeLtPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * wittTeichmullerCoeffDef_2 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

def IsPrimeCoeffLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (wittTeichmullerCoeffDef_2 p n (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)).coeff j ∈
      submoduleAbsDef_16 p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))

def IsWittTeichmullerPrimeLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * wittTeichmullerCoeffDef_8 p r m u).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittDef_18 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => m + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)

def mvpolyPolyMatrixDef_100 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (IsMatrixLinearLtPred40 j i)) : MvPolynomial ι K))
end Bin

def kappa2 (m CoreArithmeticNs3580 : ℕ) : ℕ := (2 * CoreArithmeticNs3580 + 2) ^ 4 ^ m + (m + 1) * CoreArithmeticNs3580
def wittSubspaceDef_202 (N m CoreArithmeticNs3580 : ℕ) : ℕ := 4 * N * (m + 1) * (kappa2 m CoreArithmeticNs3580 + CoreArithmeticNs3580 + 1)

def IsSubmodulePrimeInjNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m CoreArithmeticNs3580 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → kappa2 m CoreArithmeticNs3580 < p →
  ∀ (P₀ : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleAbsDef_16 p (fun _ : Fin N => m + 1) K 1 γ → γ ≤ CoreArithmeticNs3580 →
  ∀ (PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : CombinatoricsGraphNs4 fun _ : Fin N => m + 1), deg_ne_lem p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (wittDef_18 p K m N y a) (D p K I P₀) ∈ PolynomialRingsNs1822) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ kappa2 m CoreArithmeticNs3580 ∧
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (aeval ![mvpolyPolyMatrixDef_100 K y j₁, mvpolyPolyMatrixDef_100 K y j₂] h) ∈
        PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (wittSubspaceDef_202 N m CoreArithmeticNs3580)

end Arithmetic2.Roth.Subspace2
