module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs961
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev AuxNs3155 : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × AuxNs3155 S) - 1

def aux_decl_164 : Fin (r + 1) × AuxNs3155 S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev AuxNs4661 (ι : Type) : Type :=
  ((Fin (r + 1) × AuxNs3155 S) × (Fin (r + 1) × AuxNs3155 S)) ⊕ (ι × AuxNs3155 S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × AuxNs3155 S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (aux_decl_164 S r p)

def aux_sym_373 (s : S) (j : Fin 2) : AuxNs3155 S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : AuxNs3155 S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def aux_sym_282 (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : AuxNs4661 S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => aux_decl_164 S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => aux_sym_282 l s t

variable (S)

def cardDef_146 (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def aux_sym_9638 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((aux_decl_164 S r).symm j').1 ∈ Λ ((aux_decl_164 S r).symm j).1 ∧ ((aux_decl_164 S r).symm j').2 = ((aux_decl_164 S r).symm j).2) ∨
      (((aux_decl_164 S r).symm j).2 ≠ none ∧ ((aux_decl_164 S r).symm j').1 = ((aux_decl_164 S r).symm j).1)

def mvpolyDef_250 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : AuxNs3155 S)
    (q : Fin (r + 1) × AuxNs3155 S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => aux_decl_164 S r (m, κ)) (c q.1) else 0

def mvpolyDef_37 (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : AuxNs3155 S) (q : Fin (r + 1) × AuxNs3155 S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, aux_sym_373 s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : AuxNs3590 ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (cardDef_146 S ω.g).symm a with
  | .inl a => mvpolyDef_250 (ω.c a ((aux_decl_164 S r).symm j).1) ((aux_decl_164 S r).symm j).1 ((aux_decl_164 S r).symm j).2 ((aux_decl_164 S r).symm j')
  | .inr (s, t) => mvpolyDef_37 ω.M s t ((aux_decl_164 S r).symm j).1 ((aux_decl_164 S r).symm j).2 ((aux_decl_164 S r).symm j')

def aux_sym_317 {F : Type} [Field F] (c : S → F) : AuxNs3155 S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def aux_sym_3969 {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((aux_decl_164 S r).symm j).1 * aux_sym_317 c ((aux_decl_164 S r).symm j).2

end AuxNs3019.AuxNs3294.AuxNs961
