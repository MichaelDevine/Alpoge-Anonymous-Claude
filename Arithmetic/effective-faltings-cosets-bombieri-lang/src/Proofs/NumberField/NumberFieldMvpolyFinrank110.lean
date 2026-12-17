import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs36

open NumberField Height MvPolynomial Module

def auxDef_618 {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def AuxNs1381 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → mvpolyFinsetAevalDef_11 Λ G → eval z G = 0 →
    (∀ j, AuxNs410 (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def AuxNs1113 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → mvpolyFinsetAevalDef_11 Λ G → eval z G = 0 → AuxNs410 (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def AuxNs3614 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → mvpolyFinsetAevalDef_11 Λ G → (∀ p, (auxDef_618 Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (auxDef_618 Λ G p) = 0) → t = 0

def numberFieldMvpolyFinsetDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (auxDef_618 Λ G p)) ≤ auxDef_12036 (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def AuxNs1496 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → aux_decl_970 (auxDef_618 Λ G) ≤ aux_decl_970 (fun _ : Unit => G) + finrank ℚ F * Real.log N

def AuxNs2129 : Prop :=
  numberFieldMvpolyFinrankDef_16 → AuxNs1381 → AuxNs1113 → AuxNs3614 → numberFieldMvpolyFinsetDef → AuxNs1496 → auxDef_2556

end aux_sym_5167.AuxNs409.AuxNs36
