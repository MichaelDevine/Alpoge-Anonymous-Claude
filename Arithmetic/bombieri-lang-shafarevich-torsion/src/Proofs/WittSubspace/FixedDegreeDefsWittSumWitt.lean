import Proofs.WittSubspace.FixedDegreeDefsIndex

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittSumWittDef {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def wittDef_90 (x : ArtinGaloisNs1088 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    wittSumWittDef p ((δ : WittVector p _) * WittVector.map C u₁ *
      threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + threeSiteGhzOrWittVar p (fun _ : Option ι => m + 1) S (some l))

def wittDef_54 {K : Type} [Field K] [Algebra K S] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : CoreArithmeticNs16 S fun _ : Option ι => m + 1 :=
  ev K _ (wittDef_90 p m x u₁ e δ n) Q

def IsWittMatrixPropPred {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x u' t : ArtinGaloisNs1088 p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
    IsWittCoeffProdExistsPred p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ IsWittExistsPred p m K w c u ∧
    (∀ l, IsWittExistsPred p m K w c (x l)) ∧ ∀ i, ArtinGaloisNs544 p K (m + 1) w c (y i)
end Defs

def IsWittMatrixPrimeExistsPred10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (CombinatoricsGraphNs4 fun _ : Option ι => m + 1) → (CombinatoricsGraphNs4 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (mvpolyPolyDerivDef_50 p m x v Q).coeff I =
      ∑ J ∈ (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      wittSubmoduleWittDef_2 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def IsWittSubmoduleMatrixLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → AbelianHeightsNs112 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def IsWittSubmoduleMatrixLtPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatrixLinearNs166 K (m + 1) ι) (e : ι → ℤ) (x u' t : ArtinGaloisNs1088 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  IsWittMatrixPropPred p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (wittDef_54 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * wittSubmoduleWittDef_2 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittSubspaceEqPred268 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 → IsWittMatrixPrimeExistsPred10
def IsWittSubspaceEqPred1430 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittSubmoduleMatrixLtPred
def IsWittSubspaceEqPred984 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittSubmoduleMatrixLtPred2

end Arithmetic2.FixedDegree
