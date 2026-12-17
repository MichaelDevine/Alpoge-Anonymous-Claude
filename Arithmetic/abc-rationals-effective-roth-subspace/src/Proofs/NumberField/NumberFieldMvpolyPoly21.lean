import Mathlib
import Proofs.NumberField.NumberFieldFinrankIdeal23

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial

abbrev AuxStruct153 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure AuxNs781 (a N : ℕ) (G : (AuxStruct153 F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def aux_sym_81 (G H : (AuxStruct153 F)[X]) : AuxStruct153 F := Algebra.norm (AuxStruct153 F) (AdjoinRoot.mk G H)

def aux_sym_3308 (i : Fin 2) (G : (AuxStruct153 F)[X]) : (AuxStruct153 F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def aux_sym_9992 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : (AuxStruct153 F)[X] :=
  C (MvPolynomial.C α) * aux_sym_3308 0 G + C (MvPolynomial.C β) * aux_sym_3308 1 G + C lam * derivative G

structure AuxStruct29 (a N : ℕ) (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : AuxNs781 a N G
  aux_sym_6910 : lam.IsHomogeneous (a - 1)
  aux_sym_4779 : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : AuxStruct153 F, h ∣ aux_sym_81 G (derivative G) → h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def auxDef_101 (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticConditionInternal (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]
def mvpolyCoeffSumDef {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, aux_sym_4157.ht (P.coeff m)
def coeffSumDef (G : (AuxStruct153 F)[X]) : ℝ := ∑ i ∈ G.support, mvpolyCoeffSumDef (G.coeff i)
def auxDef_24 (f : F[X]) : ℝ := ∑ i ∈ f.support, aux_sym_4157.ht (f.coeff i)
end AuxNs1028

def AuxNs5300 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        aux_sym_4157.ht t ≤ A * (1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam + Real.log |(discr F : ℝ)|)

def auxDef_3550 : Prop := ∀ a N d : ℕ, ∃ A : ℝ, AuxNs5300 a N d A

def aux_sym_2011 (aux_sym_2105 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, AuxNs5300 a N d (aux_sym_2105 a N d)

def computableDef_102 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ aux_sym_2011 A

def auxDef_2433 (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      aux_sym_4157.ht t ≤ A * (1 + auxDef_24 f + Real.log |(discr F : ℝ)|)

def auxDef_12584 : Prop := ∀ N m d : ℕ, SuperellipticConditionInternal N m → ∃ A : ℝ, auxDef_2433 N m d A

def auxDef_2201 (aux_sym_2105 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticConditionInternal N m → auxDef_2433 N m d (aux_sym_2105 N m d)

def computableDef_27 : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ auxDef_2201 A

def numberFieldMvpolyFinrankDef_91 (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, auxDef_101 N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → aux_sym_4157.ht (P j / P i) ≤ A * (1 + mvpolyCoeffSumDef G + Real.log |(discr F : ℝ)|)

def auxDef_8007 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, numberFieldMvpolyFinrankDef_91 N d A

def auxDef_4419 (aux_sym_2105 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → numberFieldMvpolyFinrankDef_91 N d (aux_sym_2105 N d)

def computableDef_106 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ auxDef_4419 A

end aux_sym_5167.D
