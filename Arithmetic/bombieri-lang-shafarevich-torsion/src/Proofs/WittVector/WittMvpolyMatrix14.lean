import Proofs.WittVector.WittMvpolyMatrix30

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittMatrixSumDef (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * aux_sym_3790 p (fun _ : κ => m + 1) S a

def wittMvpolyMatrixDef_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittMatrixSumDef p m v) (wittMvpolyAlgHomDef p ρ x l)

def aux_sym_10816 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : aux_sym_3628 p (ν × A) S :=
  fun i => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l i.2

def wittMvpolyMatrixDef_9 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (aux_sym_10816 p ρ x v A)).toLinearMap
    (submoduleDef_52 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      submoduleDef_45 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def wittMvpolyPrimeDef_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν))
  (x : aux_sym_3628 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyMatrixDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDef_45 p _ K 1 k → AuxNs1480 p m K w d ((θ + k + 1) * p ^ m) (wittMvpolyAlgHomDef p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (aux_sym_6637 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v)
        (wittMvpolyEvalDef_7 p m x g Q)).coeff I

def wittMvpolyMatrixDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, aux_sym_8248 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, aux_sym_8248 p I a + U ∧ U ≤ ∑ a ∈ A, aux_sym_8248 p I a),
        wittMvpolyMatrixDef_9 p m ρ x v A U * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def auxDef_1226 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_18
def AuxNs4584 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyMatrixDef_7
def auxDef_3727 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyMatrixDef_2
def auxDef_3372 : Prop :=
  aux_sym_280.wittPrimeDef_11 → wittMvpolyPrimeDef_18 → wittMvpolyMatrixDef_7 → wittMvpolyMatrixDef_2 →
    wittMvpolyMatrixDef_10

end aux_sym_5167.AuxNs1036
