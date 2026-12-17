import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs8

open NumberField Height MvPolynomial Module

def auxDef_1897 (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def AuxNs3643 : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ auxDef_1897 q D ↔ μ.degree = D) ∧ (0 < q → (auxDef_1897 q D).card ≤ (D + 1) ^ (q - 1))

def AuxNs493 : Prop :=
  mvpolyAevalDef_2 → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (auxDef_743 q m) →
      g ∈ Submodule.span F (Set.range fun p : auxDef_1897 q (auxDef_743 q m - m) × ι => monomial p.1.1 1 * f p.2)

def AuxNs2965 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ aux_sym_10991 : auxDef_1897 q D → β, (Matrix.of fun μ ν : auxDef_1897 q D => (e (aux_sym_10991 μ)).coeff ν).det ≠ 0

def AuxNs6588 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (aux_sym_10991 : auxDef_1897 q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : auxDef_1897 q D => (e (aux_sym_10991 μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : auxDef_1897 q D => g.coeff ν)
          (Matrix.of fun μ ν : auxDef_1897 q D => (e (aux_sym_10991 μ)).coeff ν).adjugate μ) * e (aux_sym_10991 μ)

def numberFieldMatrixDetDef_26 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def AuxNs3836 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : auxDef_1897 q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def AuxNs5771 : Prop :=
  mvpolyAevalDef_2 → AuxNs3643 → AuxNs493 → AuxNs2965 → AuxNs6588 → numberFieldMatrixDetDef_26 → AuxNs3836 →
    numberFieldMvpolyFinrankDef_16

end aux_sym_5167.AuxNs409.AuxNs8
