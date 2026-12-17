import Proofs.General.AuxLemmas351
import Proofs.NumberField.NumberFieldMvpolyMatrix
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.C
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_decl_372)
open Fintype (card)
noncomputable section

abbrev AuxNs3009 (γ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → Prop
abbrev AuxStruct153 (γ τ : Type) : Type 1 := ∀ (Ω : Type) [Field Ω], (γ → Ω) → MvPolynomial τ Ω
def auxDef_1846 {γ : Type} (g : ℕ) (P : AuxNs3009 γ) : Prop := ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ g ∧ (∀ i, aux_sym_388 g (Y i)) ∧ ∀ (Ω : Type) [Field Ω] (c : γ → Ω), P Ω c ↔ mvpolyAevalDef_79 Y c
def aux_sym_360 {γ τ : Type} (g : ℕ) (p : AuxStruct153 γ τ) : Prop := ∃ R : MvPolynomial (τ ⊕ γ) ℤ, aux_sym_388 g R ∧
  ∀ (Ω : Type) [Field Ω] (c : γ → Ω), p Ω c = aeval (Sum.elim X fun j => C (c j)) R
def aux_sym_7649 {Ω : Type} [Field Ω] {N e : ℕ} (c : (Fin (N + 1) → Fin (e + 1)) → Ω) : MvPolynomial (Fin (N + 1)) Ω :=
  ∑ μ, c μ • aux_sym_10004.aux_sym_6281 Ω N e μ

structure aux_sym_5374 : Prop where
  mono : ∀ {γ τ g g'} {p : AuxStruct153 γ τ}, g ≤ g' → aux_sym_360 g p → aux_sym_360 g' p
  var : ∀ {γ τ} (t : τ), aux_sym_360 (γ := γ) 1 fun _ _ _ => X t
  par : ∀ {γ τ} (j : γ), aux_sym_360 (τ := τ) 1 fun _ _ c => C (c j)
  one : ∀ {γ τ}, aux_sym_360 (γ := γ) (τ := τ) 0 fun _ _ _ => 1
  sub : ∀ {γ τ g} {p q : AuxStruct153 γ τ}, aux_sym_360 g p → aux_sym_360 g q → aux_sym_360 (g + 1) fun Ω _ c => p Ω c - q Ω c
  mul : ∀ {γ τ g g'} {p q : AuxStruct153 γ τ}, aux_sym_360 g p → aux_sym_360 g' q → aux_sym_360 (g + g') fun Ω _ c => p Ω c * q Ω c
  pow : ∀ {γ τ g} {p : AuxStruct153 γ τ} (k : ℕ), aux_sym_360 g p → aux_sym_360 (k * g) fun Ω _ c => p Ω c ^ k
  sum : ∀ {γ τ ι : Type} [Fintype ι] {g} {p : ι → AuxStruct153 γ τ}, (∀ i, aux_sym_360 g (p i)) → aux_sym_360 (g + card ι) fun Ω _ c => ∑ i, p i Ω c
  det : ∀ {γ τ ι : Type} [Fintype ι] [DecidableEq ι] {g} {p : ι → ι → AuxStruct153 γ τ}, (∀ i j, aux_sym_360 g (p i j)) →
    aux_sym_360 (card ι * (g + card ι)) fun Ω _ c => (Matrix.of fun i j => p i j Ω c).det
  bind : ∀ {γ τ τ' g g'} {p : AuxStruct153 γ τ} {q : τ → AuxStruct153 γ τ'}, aux_sym_360 g p → (∀ t, aux_sym_360 g' (q t)) →
    aux_sym_360 (g * (g' + 2)) fun Ω _ c => bind₁ (fun t => q t Ω c) (p Ω c)
  aux_sym_7649 : ∀ {γ N e} (j : (Fin (N + 1) → Fin (e + 1)) → γ), aux_sym_360 ((e + 2) ^ (N + 2)) fun _ _ c => aux_sym_7649 (c ∘ j)
structure aux_sym_4686 : Prop where
  mono : ∀ {γ g g'} {P : AuxNs3009 γ}, g ≤ g' → auxDef_1846 g P → auxDef_1846 g' P
  iff : ∀ {γ g} {P Q : AuxNs3009 γ}, (∀ (Ω : Type) [Field Ω] c, P Ω c ↔ Q Ω c) → auxDef_1846 g P → auxDef_1846 g Q
  zero : ∀ {γ τ g} {p : AuxStruct153 γ τ}, aux_sym_360 g p → auxDef_1846 g fun Ω _ c => p Ω c = 0
  ne : ∀ {γ τ : Type} [Fintype τ] {g} {p : AuxStruct153 γ τ}, aux_sym_360 g p → auxDef_1846 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0
  and : ∀ {γ g g'} {P Q : AuxNs3009 γ}, auxDef_1846 g P → auxDef_1846 g' Q → auxDef_1846 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c
  all : ∀ {γ ι : Type} [Fintype ι] {g} {P : ι → AuxNs3009 γ}, (∀ i, auxDef_1846 g (P i)) → auxDef_1846 (card ι * g) fun Ω _ c => ∀ i, P i Ω c
  ex : ∀ {γ ι : Type} [Fintype ι] {g} {P : AuxNs3009 (γ ⊕ ι)}, auxDef_1846 g P → auxDef_1846 (g + card ι) fun Ω _ c => ∃ y, P Ω (Sum.elim c y)
  aux_sym_9758 : ∀ {γ γ' g} {P : AuxNs3009 γ} (j : γ → γ'), auxDef_1846 g P → auxDef_1846 g fun Ω _ c => P Ω (c ∘ j)
def auxDef_388 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : AuxNs3009 (Option γ)) (c : γ → aux_sym_7787) (H : ℝ), card γ ≤ g → auxDef_1846 g P → 1 ≤ H →
  (∀ j, aux_decl_372 ![1, c j] ≤ H) → (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra aux_sym_7787 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap aux_sym_7787 Ω (c j)) → IsAlgebraic aux_sym_7787 a) →
  ∃ s : Finset aux_sym_7787, s.card ≤ T 6 g ∧ (∀ a ∈ s, aux_decl_372 ![1, a] ≤ (T 6 g : ℕ) * H) ∧ ∀ a, P aux_sym_7787 (fun o => o.elim a c) → a ∈ s
def auxDef_6581 : Prop := ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (g : ℕ) (P : AuxNs3009 (γ ⊕ ι)) (E : AuxNs3009 (ι ⊕ ι)) (c : γ → aux_sym_7787) (H : ℝ),
  card γ + card ι ≤ g → auxDef_1846 g P → auxDef_1846 g E → 1 ≤ H → (∀ j, aux_decl_372 ![1, c j] ≤ H) →
  (∀ (Ω : Type) [Field Ω], Equivalence fun x y => E Ω (Sum.elim x y)) →
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra aux_sym_7787 Ω] (x : ι → Ω), P Ω (Sum.elim (algebraMap aux_sym_7787 Ω ∘ c) x) →
    ∃ y : ι → aux_sym_7787, E Ω (Sum.elim x (algebraMap aux_sym_7787 Ω ∘ y))) →
  ∀ x, P aux_sym_7787 (Sum.elim c x) → ∃ y, E aux_sym_7787 (Sum.elim x y) ∧ ∀ i, aux_decl_372 ![1, y i] ≤ (T 20 g : ℕ) * H
def finrankDef_27 : Prop := ∀ (γ ι K : Type) [Fintype γ] [Fintype ι] [Field K] [NumberField K] (g : ℕ) (P : AuxNs3009 (γ ⊕ ι)) (c : γ → K)
  (σ : K →+* aux_sym_7787) (x : ι → aux_sym_7787), card ι ≤ g → auxDef_1846 g P → P aux_sym_7787 (Sum.elim (σ ∘ c) x) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra K E) (y : ι → E), Module.finrank K E ≤ T 8 g ∧ P E (Sum.elim (algebraMap K E ∘ c) y)

end
end AuxNs3482.C
