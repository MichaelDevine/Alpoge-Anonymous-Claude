import Proofs.WittVector.WittMvpolyMatrix22

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def wittMvpolyAlgHomDef (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (wittMvpolyRingHomDef p K x (ρ i))

def AuxNs1480 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, AuxNs1362 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def wittMvpolyEvalDef_7 (x : aux_sym_3628 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) : AuxStruct4 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def wittMvpolyPrimeDef_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
    ∃ g, AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g

def wittMvpolySubmoduleDef_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
  AuxNs1402 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyPrimeDef_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDef_45 p _ K 1 k → wittMvpolyCoeffDef_2 p m ρ t k Q →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g → index p m Γ I ≤ T →
  ∑ i, aux_sym_8248 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I ∈
      submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyMatrixDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (wittMvpolyAlgHomDef p ρ x) g →
  (∀ I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, aux_sym_8248 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈
      submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, aux_sym_8248 p I a + 3 * p ^ m ≤ t * p ^ m → (aux_sym_6637 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleDef_112 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def wittMvpolyPrimeDef_55 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S),
  k < t → wittMvpolyCoeffDef_2 p m ρ t k Q → IsUnit (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) → Q = 0

def AuxNs3601 : Prop := aux_sym_280.wittPrimeDef_11 → mvpolyMatrixCoeffDef_3 → wittMvpolyPrimeDef_31
def AuxNs4683 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolySubmoduleDef_26
def AuxNs2299 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_45
def auxDef_1529 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 → wittMvpolyMatrixDef_10

end aux_sym_5167.AuxNs1036
