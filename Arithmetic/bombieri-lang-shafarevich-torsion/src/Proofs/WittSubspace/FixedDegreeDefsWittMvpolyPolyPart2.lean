import Proofs.WittSubspace.FixedDegreeDefsIndex

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def wittMvpolyPolyDef_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (wittMvpolyPolyDef_6 p K x (ρ i))

def LinearRecurrenceNs38 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, ArtinGaloisNs544 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def wittMvpolyDef_30 (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) : CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def IsWittMvpolyPolyExistsPred32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) →
    ∃ g, LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g

def IsWittMvpolyPolyLePred52 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) → LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g →
  AbelianHeightsNs112 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyLePred46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ IsSubmoduleAbsLePred p _ K 1 k → IsWittMvpolyPropPred4 p m ρ t k Q →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) → IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, absDef_436 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I ∈
      submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyEqPred16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (wittMvpolyPolyDef_8 p ρ x) g →
  (∀ I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I' ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, absDef_436 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittMvpolyDef_30 p m x g Q).coeff I' ∈
      submodulePrimeDef_6 p K (m + 1) k (fun i : ν => wittMvpolyPolyDef_6 p K x (ρ i)) * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, absDef_436 p I a + 3 * p ^ m ≤ t * p ^ m → (mvpolyPolyDerivDef_50 p m x v Q).coeff I ∈
    (𝔅 ⊔ submodulePrimeDef_6 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyPolyDef_6 p K x (ρ i.1)) fun a => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l a) *
      wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def IsWittMvpolyPolyEqZeroPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S),
  k < t → IsWittMvpolyPropPred4 p m ρ t k Q → IsUnit (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) → Q = 0

def MatrixLinearGradedNs2 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → MvpolyPolyMatrixStruct54 → IsWittMvpolyPolyExistsPred32
def WittSubspaceLemmasNs2 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred52
def WittSubspaceNs384 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred46
def IsWittSubspaceEqPred156 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → PolynomialRingsNs2118 → IsWittMvpolyPolyEqPred16

end Arithmetic2.FixedDegree
