import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittMvpolyPolyDef_24 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a

def wittMvpolyDef_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittMvpolyPolyDef_24 p m v) (wittMvpolyPolyDef_8 p ρ x l)

def wittMvpolyDef_48 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : ArtinGaloisNs1088 p (ν × A) S :=
  fun i => ∑ l, wittMvpolyPolyDef_6 p K x (pderiv l (ρ i.1)) * v l i.2

def submoduleWittMvpolyDef_2 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (wittMvpolyDef_48 p ρ x v A)).toLinearMap
    (IsSubmoduleAbsLePred4 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      IsSubmoduleAbsLePred p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def IsWittMvpolyPolyLePred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν))
  (x : ArtinGaloisNs1088 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittMvpolyDef_30 p m x g Q).coeff I' ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def IsWittMvpolyPolyLePred34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ IsSubmoduleAbsLePred p _ K 1 k → LinearRecurrenceNs38 p m K w d ((θ + k + 1) * p ^ m) (wittMvpolyPolyDef_8 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (mvpolyPolyDerivDef_50 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v)
        (wittMvpolyDef_30 p m x g Q)).coeff I

def IsWittMvpolyPolyLePred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l) ∧ ∀ a, ArtinGaloisNs544 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyDef_8 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, absDef_436 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, absDef_436 p I a + U ∧ U ≤ ∑ a ∈ A, absDef_436 p I a),
        submoduleWittMvpolyDef_2 p m ρ x v A U * wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def IsWittSubspaceEqPred112 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred24
def WittSubspaceEvalNs8 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred34
def IsWittSubspaceEqPred434 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred12
def IsWittSubspaceEqPred386 : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → IsWittMvpolyPolyLePred24 → IsWittMvpolyPolyLePred34 → IsWittMvpolyPolyLePred12 →
    IsWittMvpolyPolyEqPred16

end Arithmetic2.FixedDegree
