import Proofs.WittVector.WittMvpolyMatrix30

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittMvpolyEvalDef {S σ ν : Type} [CommRing S] (x : aux_sym_3628 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def idealFinsetDef (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (AuxStruct4 S fun _ : κ => m + 1) where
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

def wittMvpolyPrimeDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : AuxNs536 K (m + 1) ν), 2 * m + 2 ≤ Γ →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
    ev K _ (fun i => wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) +
          aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealFinsetDef p m Γ T (σ ⊕ ν) S

def wittPrimeCoeffDef_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : AuxNs536 K (m + 1) ν) (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1),
  M ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDef_45 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, aux_sym_8248 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submoduleDef_112 p K (m + 1) k r

def wittMvpolyPrimeDef_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : AuxNs536 K (m + 1) (σ ⊕ ν)) (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g → B ∈ submoduleDef_45 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittMvpolyEvalDef p m x g) B).coeff I ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def wittMvpolyPrimeDef_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
    ∃ V : AuxStruct4 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ submoduleDef_114 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (aux_sym_343 ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealFinsetDef p m Γ T (σ ⊕ ν) S

def AuxNs3341 : Prop := AuxNs312 → wittMvpolyPrimeDef_7
def AuxNs6489 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_44
def AuxNs3952 : Prop :=
  aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_37

end aux_sym_5167.AuxNs1036
