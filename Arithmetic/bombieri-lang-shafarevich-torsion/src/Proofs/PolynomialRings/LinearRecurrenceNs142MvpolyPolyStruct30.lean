import Proofs.LinearRecurrence.LinearRecurrenceNs84MatrixExistsLin
import Proofs.PolynomialRings.KPolynomialRingsNs1530

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

abbrev MvpolyPolyStruct30 : Type := integralClosure ℤ AlgebraicNumbers

def PolynomialRingsNs1106 {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem PolynomialRingsNs1106.core_arithmetic_eq_zero_lem_8 (h : PolynomialRingsNs1106 d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem PolynomialRingsNs1106.mono (h : PolynomialRingsNs1106 d P) (k : ∀ b, P b → Q b) : PolynomialRingsNs1106 d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem PolynomialRingsNs1106.linear_recurrence_eq_of_computable_lem (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : PolynomialRingsNs1106 d P :=
  ⟨_, h, k, fun _ => id⟩

theorem PolynomialRingsNs1106.val (a : α) (h : P (d a)) : PolynomialRingsNs1106 d P :=
  ⟨(· = a), (LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable AlgebraicNumbers]

class ComputableInjTypeclass (R : Type) [CommRing R] [Algebra R AlgebraicNumbers] where
  supp_coeff_eq_lem_16 : ℕ → R
  surj : Function.Surjective supp_coeff_eq_lem_16
  comp : Computable fun n => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 n)
  inj : Function.Injective (algebraMap R AlgebraicNumbers)

export ComputableInjTypeclass (supp_coeff_eq_lem_16)

noncomputable instance : ComputableInjTypeclass AlgebraicNumbers where
  supp_coeff_eq_lem_16 n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]

def linearRecurrenceDef_4 {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (supp_coeff_eq_lem_16 (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def SchemesCurvesNs116 (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → LinearRecurrenceNs8, Computable (fun a => (t a).tensorLiouvilleDef_16) ∧ ∀ a i v, F a i v = (t a).eval (linearRecurrenceDef_4 (e i) v)

def MatrixLinearNs718 (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → LinearRecurrenceNs106, Computable (fun a => (φ a).tensorLiouvilleDef_16) ∧
    ∀ a i v, P a i v ↔ (φ a).MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 (e i) v)

def WittSubspaceNs282 (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, SchemesCurvesNs116 e fun a i v => F a i fun k => v (n k)

def WittSubspaceNs1102 (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, MatrixLinearNs718 e fun a i v => P a i fun k => v (n k)

end

abbrev ArtinGaloisNs1958 {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev ArtinGaloisNs78 {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  WittSubspaceNs1102 (Ω := fun _ => Ω) (ArtinGaloisNs1958 e) fun (_ : Unit) _ x => Z x

variable (R) in
structure MatrixLinearNs730 : Type 1 where
  Ω : Type
  [polynomialRingsDef_528 : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] MatrixLinearNs730.polynomialRingsDef_528 MatrixLinearNs730.cl

abbrev CoreArithmeticNs3006 : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def combinatoricsGraphDef_34 (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def matrix_linear_eq_of_mvpoly_poly_lem_274 (m : CoreArithmeticNs3006) : MvPolynomial σ R :=
  (m.map fun t => C (supp_coeff_eq_lem_16 t.2) * (t.1.map (combinatoricsGraphDef_34 R σ)).prod).sum

open Classical in
noncomputable def mvpoly_poly_coeff_le_lem_12 (L : List CoreArithmeticNs3006) : Finset (MvPolynomial σ R) := (L.map (matrix_linear_eq_of_mvpoly_poly_lem_274 R σ)).toFinset

variable {R σ}

def WittSubspaceNs1200 {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List CoreArithmeticNs3006, Computable L ∧ ∀ a, S a = mvpoly_poly_coeff_le_lem_12 R σ (L a)

end LinearRecurrenceNs142
