module
public import Proofs.NumberField.NumberFieldMvpolyMatrix89
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs4317

open aux_sym_4157 MvPolynomial Module

structure AuxNs6245 (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  intermediate_field_fld_3 : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] AuxNs6245.field AuxNs6245.charZero

variable {R : ℕ}

def AuxNs6245.AuxNs5088 (Q : AuxNs6245 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def AuxNs6245.AuxNs235 (Q : AuxNs6245 R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def AuxNs6245.aux_sym_163 (Q : AuxNs6245 R) (n : ℕ) (aux_sym_1508 : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  intermediate_field_fld_3 := Q.intermediate_field_fld_3
  n := n
  aux_sym_1508 := aux_sym_1508
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def aux_sym_3533 {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (aux_sym_1508 : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  matrixDetDef_6 (x ∘ e) (fun j i => aux_sym_1508 j (x (e i))) I

def aux_sym_268 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def auxDef_437 {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem aux_eq_lem_1335 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    aux_sym_268 z θ (auxDef_437 l) = z l := by
  simp [aux_sym_268, auxDef_437]

theorem aux_eq_lem_8633 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : aux_sym_268 z θ 0 = 1 := by
  simp [aux_sym_268]

theorem aux_eq_lem_2170 {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : aux_sym_268 z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [aux_sym_268]

end aux_sym_5167.AuxNs3151.AuxNs4317
