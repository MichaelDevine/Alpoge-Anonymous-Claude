import Proofs.MatrixLinear.WittSubspaceNs696MatrixLinearNs966
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittTeichmullerCoeffDef_2 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittTeichmullerCoeffDef_8 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def IsWittTeichmullerPrimeLtPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * wittTeichmullerCoeffDef_2 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittDef_18 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => m + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : ι => m +
      1) K (y b i)

def mvpolyPolyMatrixDef_100 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (IsMatrixLinearLtPred40 j i)) :
      MvPolynomial ι K))
end Bin

def wittSubspaceDef_302 (m CoreArithmeticNs3580 : ℕ) : ℕ := (CoreArithmeticNs3580 + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * CoreArithmeticNs3580
def wittSubspaceDef_252 (N m CoreArithmeticNs3580 : ℕ) : ℕ := 4 * N * (m + 1) * (wittSubspaceDef_302 m CoreArithmeticNs3580 + CoreArithmeticNs3580 + 1)

def IsPrimeInjNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m CoreArithmeticNs3580 : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → wittSubspaceDef_302 m CoreArithmeticNs3580 < p →
  ∀ (P₀ : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleAbsDef_16 p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ CoreArithmeticNs3580 →
  ∀ (PolynomialRingsNs1822 : Submodule K (CoreArithmeticNs16 K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : CombinatoricsGraphNs4 fun _ : Fin N => m + 1), deg_ne_lem p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (wittDef_18 p K m N y a) (D p K I P₀) ∈ PolynomialRingsNs1822) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ wittSubspaceDef_302 m CoreArithmeticNs3580 ∧
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (aeval ![mvpolyPolyMatrixDef_100 K y j₁, mvpolyPolyMatrixDef_100 K y j₂] h) ∈
        PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (wittSubspaceDef_252 N m CoreArithmeticNs3580)

end ExplicitBounds.WittSubspaceNs696
