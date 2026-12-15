import Proofs.WittSubspace.FixedDegreeDefsWittSumWitt

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittMatrixWittDef [DecidableEq ι] (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def wittDef_14 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : ArtinGaloisNs1088 p (Option ι) (CoreArithmeticNs16 S fun _ : Option ι => m + 1) :=
  let Y := threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittSumWittDef p h (-e l) n - 1
end Defs

def IsWittPrimeSuppLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S)
  (I : CombinatoricsGraphNs4 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (mvpolyPolyDerivDef_50 p m x (wittMatrixWittDef p x u₁ e δ) Q).coeff I = ∑ J ∈ (wittDef_54 p m Q x u₁ e δ n).support,
      (wittDef_54 p m Q x u₁ e δ n).coeff J * (ev K _ (wittDef_14 p m u₁ e δ n) (monomial J 1)).coeff I

def IsWittPrimeCoeffLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def IsWittPrimeLePred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : CombinatoricsGraphNs4 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (wittDef_14 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def IsWittSubspaceEqPred1490 : Prop := CoreArithmeticNs160 → IsWittPrimeSuppLePred
def IsWittSubspaceEqPred678 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittPrimeCoeffLePred
def IsWittSubspaceEqPred12 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittPrimeCoeffLePred → IsWittPrimeLePred4
def IsWittSubspaceEqPred1110 : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → IsWittPrimeSuppLePred → IsWittPrimeLePred4 → IsWittMatrixPrimeExistsPred10

end Arithmetic2.FixedDegree
