import Proofs.NumberField.NumberFieldFinrankRingHom7
import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.MvPolynomial.MvpolyMatrixCard

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (aux_sym_9092 (Fin g)))

def AuxNs3529 (q : ℕ) (F : V (Fin g) → ℂ) : Prop := aux_sym_8435 Ω q F ∧ ∀ l ∈ L, aux_sym_79 q (aux_sym_152 l) F = F

noncomputable def aux_sym_167 (r : ℕ) (t : aux_sym_9092 (Fin g)) (a : V (Fin g)) : ℂ := aux_sym_79 1 (aux_sym_152 t) (aux_sym_4578 Ω) ((r : ℝ) • a)

variable {L}

def AuxNs3684 (u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)) (n : ℕ) (a a' : aux_sym_9092 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : aux_sym_9092 (Fin g)) = ((n : ℚ)⁻¹ • a' : aux_sym_9092 (Fin g))

def AuxNs2310 (σ : RingAut ℂ) (u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', AuxNs3684 u n a a' → σ (F (aux_sym_152 a)) = F' (aux_sym_152 a')

end

structure AuxNs3983 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (aux_sym_9092 (Fin g))
  action : Γ →* AddMonoid.End (aux_sym_9092 (Fin g) ⧸ lattice)
  aux_sym_5808 : aux_sym_4990 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ AuxStruct291 _
  exponent : ∀ l ∈ AuxStruct291 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', AuxNs3684 (action σ) n a a' → AuxNs3684 (action σ) n b b' →
    σ.1 (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', AuxNs3529 Ω lattice (r ^ 2) F ∧ AuxNs3529 Ω lattice (r ^ 2) F' ∧
    AuxNs2310 σ.1 (action σ) F F'

namespace AuxNs3983
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : AuxNs3983 g k Γ)

def aux_decl_66 : Set (aux_sym_9092 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def AuxNs6579 (r : ℕ) : Prop := ∀ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F →
  (∀ a : aux_sym_9092 (Fin g), (a : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 → F (aux_sym_152 a) = 0) → F = 0

structure MatrixLinearMapComplexStruct2 (p : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, aux_sym_5201 X.Ω (aux_sym_152 (p a)) = N *ᵥ aux_sym_5201 X.Ω (aux_sym_152 a)
  adjoint : ∀ a b, aux_sym_4960 (p a) b = aux_sym_4960 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  aux_sym_940 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end AuxNs3983

def numberFieldFinrankComputableDef_8 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : AuxNs3983 (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : AuxStruct92 A | IsOfFinAddOrder P ∧ ∀ s : AuxNs181 K, s • P = P}.encard ≤ X.aux_decl_66.encard

def auxDef_7100 : Prop := ∀ g Γ (X : AuxNs3983 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : AuxNs3983 (g * Γ.index) 1 ⊤, X.aux_decl_66.encard ≤ Y.aux_decl_66.encard

def auxDef_6928 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : AuxNs3983 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.AuxNs6579 r → ∃ p, X.MatrixLinearMapComplexStruct2 p (H t).factorial ∧
    ∀ y ∈ X.aux_decl_66, ∃ a, (H t).factorial • y = (p a : aux_sym_9092 (Fin g))

def auxDef_6425 : Prop := ∀ g k c Γ (X : AuxNs3983 g k Γ) p, c ≠ 0 → X.MatrixLinearMapComplexStruct2 p c →
  ∃ g' < g, ∃ Y : AuxNs3983 g' (k * k * c) Γ,
    {y ∈ X.aux_decl_66 | ∃ a, y = (p a : aux_sym_9092 (Fin g))}.encard ≤ Y.aux_decl_66.encard

def computableDef_154 : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : AuxNs3983 g k ⊤), g + k ≤ t → X.AuxNs6579 (r t) → X.aux_decl_66.encard ≤ B t

end AuxNs4304
