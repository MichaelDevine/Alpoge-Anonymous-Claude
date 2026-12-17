import Proofs.Computability.ComputableListEvalExists
import Proofs.MvPolynomial.MvpolyPolyIdeal26

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

abbrev aux_sym_924 : Type := integralClosure ℤ aux_sym_4014

def AuxNs3287 {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem AuxNs3287.aux_sym_249 (h : AuxNs3287 d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem AuxNs3287.mono (h : AuxNs3287 d P) (k : ∀ b, P b → Q b) : AuxNs3287 d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem AuxNs3287.aux_sym_152 (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : AuxNs3287 d P :=
  ⟨_, h, k, fun _ => id⟩

theorem AuxNs3287.val (a : α) (h : P (d a)) : AuxNs3287 d P :=
  ⟨(· = a), (aux_sym_7783.aux_eq_lem_7371 Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable aux_sym_4014]

class aux_sym_8072 (R : Type) [CommRing R] [Algebra R aux_sym_4014] where
  aux_sym_7769 : ℕ → R
  surj : Function.Surjective aux_sym_7769
  comp : Computable fun n => algebraMap R aux_sym_4014 (aux_sym_7769 n)
  inj : Function.Injective (algebraMap R aux_sym_4014)

export aux_sym_8072 (aux_sym_7769)

noncomputable instance : aux_sym_8072 aux_sym_4014 where
  aux_sym_7769 n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]

def aux_decl_410 {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (aux_sym_7769 (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def aux_sym_1065 (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → aux_sym_170, Computable (fun a => (t a).aux_sym_293) ∧ ∀ a i v, F a i v = (t a).eval (aux_decl_410 (e i) v)

def aux_sym_2504 (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → aux_sym_7387, Computable (fun a => (φ a).aux_sym_293) ∧
    ∀ a i v, P a i v ↔ (φ a).AuxNs1608 ∅ ∅ (aux_decl_410 (e i) v)

def aux_sym_2464 (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, aux_sym_1065 e fun a i v => F a i fun k => v (n k)

def aux_sym_9950 (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, aux_sym_2504 e fun a i v => P a i fun k => v (n k)

end

abbrev aux_sym_6738 {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev AuxNs399 {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  aux_sym_9950 (Ω := fun _ => Ω) (aux_sym_6738 e) fun (_ : Unit) _ x => Z x

variable (R) in
structure aux_sym_2554 : Type 1 where
  Ω : Type
  [aux_sym_4696 : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] aux_sym_2554.aux_sym_4696 aux_sym_2554.cl

abbrev aux_sym_8100 : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def aux_sym_379 (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def aux_sym_5331 (m : aux_sym_8100) : MvPolynomial σ R :=
  (m.map fun t => C (aux_sym_7769 t.2) * (t.1.map (aux_sym_379 R σ)).prod).sum

open Classical in
noncomputable def mvpoly_finset_aux (L : List aux_sym_8100) : Finset (MvPolynomial σ R) := (L.map (aux_sym_5331 R σ)).toFinset

variable {R σ}

def AuxNs6840 {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List aux_sym_8100, Computable L ∧ ∀ a, S a = mvpoly_finset_aux R σ (L a)

end aux_sym_9224
