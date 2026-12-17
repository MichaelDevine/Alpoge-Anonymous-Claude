import Proofs.MvPolynomial.MvpolyComputableFinset5
import Proofs.MvPolynomial.MvpolyPolyMatrix48

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 V.aux_sym_7037

variable {α β : Type} [Primcodable α] [Primcodable β]

def AuxNs4079 (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → AuxNs44, Computable c ∧ ∀ a, (c a).val X = p a

def aux_sym_4646 (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def auxDef_258 (E : List AuxNs44) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (aux_sym_4646 x y) = 0

def AuxNs344 (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List AuxNs44, Computable E ∧ ∀ a x, R a x ↔ auxDef_258 (E a) x

def AuxNs125 (R : α → (ℕ → ℂ) → Prop) : Prop := AuxNs344 R ∧ AuxNs344 fun a x => ¬ R a x

def aux_sym_170 (φ : α → (ℕ → ℂ) → ℂ) : Prop := AuxNs344 fun a x => x 0 = φ a fun i => x (i + 1)

def aux_sym_688 {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : AuxNs44) : ℕ := (c.map fun m => m.2.length + 1).sum

def aux_decl_83 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def aux_sym_357 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def AuxNs4317 (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure MvpolyMatrixDetStruct3 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : AuxNs4079 p → Computable f → AuxNs4079 fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → AuxNs4079 fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → AuxNs4079 fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : AuxNs4079 p → AuxNs4079 q → AuxNs4079 fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : AuxNs4079 p → AuxNs4079 q → AuxNs4079 fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : AuxNs4079 p → AuxNs4079 q → AuxNs4079 fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → AuxNs4079 p → AuxNs4079 q →
    AuxNs4079 fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → AuxNs4079 p →
    AuxNs4079 fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → AuxNs4079 p →
    AuxNs4079 fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : AuxNs4079 p → AuxNs4079 q →
    AuxNs4079 fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → AuxNs4079 p →
    AuxNs4079 fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : AuxNs4079 p → ComputablePred fun a => p a = 0
  deriv : Computable₂ AuxNs44.aux_decl_81
  size : Computable size
  bounded {τ : Type} (c : AuxNs44) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → aux_sym_388 (AuxNs5782.size c) (c.val v)
  enumerate : ∃ l : ℕ → List AuxNs44, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, aux_sym_388 s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure AuxNs1838 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  computable_fld {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  fld_2807 {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  aux_sym_6779 {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure AuxNs5158 : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → aux_sym_688 fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : aux_sym_688 e → aux_sym_688 e' →
      aux_sym_688 fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → aux_sym_688 e → aux_sym_688 fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : aux_sym_688 e → Computable f → aux_sym_688 fun c => e (f c)

structure RingHomComplexComputableStruct : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : AuxNs344 R → Computable f →
    Computable v → AuxNs344 fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → AuxNs344 fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : AuxNs4079 p → AuxNs125 fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : AuxNs344 R → AuxNs344 S → AuxNs344 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : AuxNs344 R → AuxNs344 S → AuxNs344 fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : AuxNs344 R → Computable l →
    AuxNs344 fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : AuxNs344 R → Computable l →
    AuxNs344 fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (AuxNs344 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → AuxNs344 fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : AuxNs344 R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure MatrixDetComputableStruct : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : aux_sym_170 φ → Computable f →
    Computable v → aux_sym_170 fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → aux_sym_170 fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → aux_sym_170 fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → AuxNs44} {φ : α × ℕ → _} : Computable c → aux_sym_170 φ →
    aux_sym_170 fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : aux_sym_170 φ → aux_sym_170 ψ → aux_sym_170 fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : aux_sym_170 φ → aux_sym_170 ψ → aux_sym_170 fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : aux_sym_170 φ → aux_sym_170 ψ → aux_sym_170 fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : aux_sym_170 φ → aux_sym_170 ψ → aux_sym_170 fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : aux_sym_170 φ → Computable n → aux_sym_170 fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → aux_sym_170 φ → aux_sym_170 ψ →
    aux_sym_170 fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : aux_sym_170 φ → aux_sym_170 ψ →
    aux_sym_170 fun (p : α × ℕ) x => aux_decl_83 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → aux_sym_170 ψ →
    aux_sym_170 fun (p : α × ℕ) x => aux_sym_357 (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : aux_sym_170 φ → Computable l →
    aux_sym_170 fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : aux_sym_170 φ → Computable l →
    aux_sym_170 fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → aux_sym_170 φ →
    aux_sym_170 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  aux_sym_5172 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : aux_sym_688 e → aux_sym_170 φ →
      (aux_sym_170 fun a x => ∑ i, φ (a, e a i) x) ∧ aux_sym_170 fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : aux_sym_170 φ → aux_sym_170 ψ → AuxNs125 fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : AuxNs125 R → AuxNs125 fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : AuxNs125 R → AuxNs125 S → AuxNs125 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : AuxNs125 R → AuxNs125 S → AuxNs125 fun a x => R a x ∨ S a x
  computable_list_fld {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : AuxNs125 R → Computable l →
    (AuxNs125 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ AuxNs125 fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : AuxNs125 R → Computable n →
    (AuxNs125 fun a x => ∀ i < n a, R (a, i) x) ∧ AuxNs125 fun a x => ∃ i < n a, R (a, i) x
  fld_1261 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : aux_sym_688 e → AuxNs344 R →
      (AuxNs344 fun a x => ∀ i, R (a, e a i) x) ∧ AuxNs344 fun a x => ∃ i, R (a, e a i) x

def auxDef_132 : Prop := ∀ (E : List AuxNs44) (T : List ℕ), (∀ x, auxDef_258 E x → ¬ AuxNs4317 T x) →
  ∃ D : AuxNs44, D.val (aux_sym_357 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, auxDef_258 E x → D.val (aux_sym_357 T x) = 0

def complexComputableListDef : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), AuxNs344 R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ AuxNs4317 (T a) x

def AuxNs6314 : Prop := mvpolyCoeffMultisetDef → AuxNs1838 → MvpolyMatrixDetStruct3

def AuxNs3870 : Prop := mvpolyCoeffMultisetDef → MvpolyMatrixDetStruct3 → RingHomComplexComputableStruct

def AuxNs6615 : Prop := mvpolyCoeffMultisetDef → MvpolyMatrixDetStruct3 → RingHomComplexComputableStruct → MatrixDetComputableStruct

def AuxNs2592 : Prop := mvpolyCoeffMultisetDef → auxDef_132

def AuxNs3763 : Prop := mvpolyCoeffMultisetDef → MvpolyMatrixDetStruct3 → AuxNs1838 → RingHomComplexComputableStruct → MatrixDetComputableStruct → auxDef_132 → complexComputableListDef

end aux_sym_5167.AuxNs5782
