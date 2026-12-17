module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def AuxNs2099 (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def derivationSubmoduleAlgHomDef (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def intermediateFieldMvpolyAevalDef_7 {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def auxDef_3312 : Prop :=
  ∀ G G' : ℕ → ℕ, aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G' → aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263 →
    aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622 → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) →
    numberFieldMvpolyFinrankDef_12 G' (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G')

def AuxNs6160 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (G : ω.AuxNs4382), ω.aux_decl_392 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.AuxStruct13 K), ω.auxDef_5983 o ξ → P.AuxNs346 ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    derivationSubmoduleAlgHomDef (fun (D : Derivation E K K) a => ω.aux_sym_42 a o ξ D) (fun _ => True) →
    ∀ p q s : G.AuxStruct13 E, P.AuxNs3351 E p → P.AuxNs3351 E q → P.AuxNs3351 E s → P.AuxNs3351 E (p - q + s)

def AuxNs2655 : Prop := AuxNs6160 → ∀ A B, numberFieldMvpolyFinrankDef_12 A B → numberFieldMvpolyFinrankDef_33 A B

def auxDef_1468 : Prop := ∀ A B, numberFieldMvpolyFinrankDef_33 A B → auxDef_8294

def AuxNs1345 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.auxDef_5983 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.aux_sym_42 a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def intermediateFieldDerivationMvpolyDef_5 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ ω : AuxNs3590 ρ, ω.aux_decl_392 → ω.aux_sym_223 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.auxDef_5983 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.aux_sym_42 a o ξ D
    derivationSubmoduleAlgHomDef w (AuxNs2099 w) ∧ ∃ C : IntermediateField E K,
      (∀ D, AuxNs2099 w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, AuxNs2099 w D → D f = 0) → f ∈ C

def AuxNs1822 : Prop := AuxNs1345 → intermediateFieldDerivationMvpolyDef_5

def AuxNs1690 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_sym_223 →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.auxDef_5983 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.auxDef_5983 o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.aux_sym_42 a o' y D') = n • ∑ a, lam i a • ω.aux_sym_42 a o ξ D

def mvpolyDef_284 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ ω : AuxNs3590 ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.auxDef_5983 o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.aux_sym_42 a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, AuxNs2099 w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ intermediateFieldMvpolyAevalDef_7 F y

def AuxNs4535 : Prop := aux_sym_4157.auxDef_8874 → mvpolyDef_284

def intermediateFieldNumberFieldDerivationDef_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), AuxNs70 ρ →
  ∀ (ω : AuxNs3590 ρ) (_ : ω.AuxNs4382), ω.aux_decl_392 → ω.aux_sym_223 → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.auxDef_5983 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → intermediateFieldMvpolyAevalDef_7 F ξ →
    derivationSubmoduleAlgHomDef (fun (D : Derivation E K K) a => ω.aux_sym_42 a o ξ D) fun _ => True

def AuxNs5074 : Prop := intermediateFieldDerivationMvpolyDef_5 → AuxNs1690 → mvpolyDef_284 → intermediateFieldNumberFieldDerivationDef_5

def auxDef_670 : Prop := intermediateFieldNumberFieldDerivationDef_5 → AuxNs6160 → auxDef_11635

end AuxNs3019.AuxNs3294
