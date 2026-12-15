import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittMvpolyDef_2 {S σ ν : Type} [CommRing S] (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def idealDef_16 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (CoreArithmeticNs16 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def IsWittMvpolyPolyLePred8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : MatrixLinearNs166 K (m + 1) ν), 2 * m + 2 ≤ Γ →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g →
    ev K _ (fun i => wittMvpolyPolyDef_6 p K (wittMvpolyDef_2 p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (wittMvpolyPolyDef_6 p K x (ρ i)) +
          threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealDef_16 p m Γ T (σ ⊕ ν) S

def IsWittPrimeSumLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : MatrixLinearNs166 K (m + 1) ν) (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1),
  M ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : ν => m + 1) K 1 k →
  ∑ i, absDef_436 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submodulePrimeDef_6 p K (m + 1) k r

def IsWittMvpolyPolyLePred44 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)) (I : CombinatoricsGraphNs4 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g → B ∈ IsSubmoduleAbsLePred p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittMvpolyDef_2 p m x g) B).coeff I ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def IsWittMvpolyPolyLePred38 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l)) → IsWittExistsPred p m K w c (wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)) →
  LinearRecurrenceNs38 p m K w ((c + k + 2) ^ 4) T (wittMvpolyPolyDef_8 p ρ x) g →
    ∃ V : CoreArithmeticNs16 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ wittSubmoduleWittDef_2 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (wittMvpolyPolyDef_6 p K (wittMvpolyDef_2 p m x g) (matrixDetDerivDef ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealDef_16 p m Γ T (σ ⊕ ν) S

def WittSubspaceNs552 : Prop := CoreArithmeticNs160 → IsWittMvpolyPolyLePred8
def WittSubspaceGradedNs : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred44
def MatrixLinearSlopeNs : Prop :=
  CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → CoreArithmeticNs160 → IsWittMvpolyPolyLePred38

end Arithmetic2.FixedDegree
