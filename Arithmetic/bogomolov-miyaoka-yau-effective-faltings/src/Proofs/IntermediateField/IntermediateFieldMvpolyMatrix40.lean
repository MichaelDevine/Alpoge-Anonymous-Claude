import Proofs.MvPolynomial.MvpolyComplexComputableDefs3

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

def listDef_5 : Prop := ∀ E : ℕ → List AuxNs44, (∀ N, ∃ x, ∀ i ≤ N, auxDef_258 (E i) x) → ∃ x, ∀ i, auxDef_258 (E i) x

structure aux_decl_904 : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, aux_sym_7859 x x'
  shadow (E : List AuxNs44) (x x' : ℕ → ℂ) : aux_sym_7859 x x' → auxDef_258 E x → auxDef_258 E x'
  witness (E : List AuxNs44) (x : ℕ → ℂ) : auxDef_258 E x → ∃ y, (∀ c ∈ E, c.val (aux_sym_4646 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : aux_sym_7859 x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → aux_sym_7859 (aux_decl_83 t x) (aux_decl_83 t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : AuxNs44, p.val (aux_decl_83 t x) = 0 ∧ ∃ t', p.val (aux_decl_83 t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def auxDef_10232 : Prop := ∀ (E : List AuxNs44) (x : ℕ → ℂ), ¬auxDef_258 E x → ∃ (A : List AuxNs44) (d : AuxNs44),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬auxDef_258 E x'

def AuxNs2684 : Prop := ∀ (E : List AuxNs44) (x : ℕ → ℂ), auxDef_258 E x → ∃ (A w r : List AuxNs44) (d : AuxNs44) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (aux_sym_4646 x' fun i => (r.getD i []).val (aux_decl_83 θ x') / d.val x') = 0

def auxDef_218 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), AuxNs344 R →
  AuxNs344 fun a x => ¬R a x

def AuxNs255 : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), AuxNs344 S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def AuxNs36 : Prop := ∃ W : ℕ → ℕ, AuxNs5212 W ∧ ∀ (E : List AuxNs44) (x : ℕ → ℂ), ∃ p : AuxNs44, encode p ≤ W (encode E) ∧
  (∃ t, p.val (aux_decl_83 t x) ≠ 0) ∧ ((∀ t, auxDef_258 E (aux_decl_83 t x) → p.val (aux_decl_83 t x) = 0) ∨
    ∀ t, ¬auxDef_258 E (aux_decl_83 t x) → p.val (aux_decl_83 t x) = 0)

structure aux_decl_493 : Prop where
  aux_sym_2772 (E : List AuxNs44) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : AuxNs44) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, AuxNs5212 G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, AuxNs5212 G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  aux_sym_3679 (E : List AuxNs44) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → auxDef_258 E x → auxDef_258 E x'
  aux_sym_5460 (V : Type) (c : AuxNs44) (v : ℕ → Option V) : aux_sym_5460 (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure MvpolyComplexCardStruct (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : AuxNs680 (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : aux_sym_5460 p ≤ b → AuxNs680 (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : AuxNs680 b R → AuxNs680 (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, AuxNs680 b (R j)) →
    AuxNs680 (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : AuxNs680 b R → AuxNs680 (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : AuxNs680 b R → (∀ v, e v ≤ b) →
    ∃ E : List AuxNs44, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ auxDef_258 E x

def auxDef_13715 : Prop := ∃ G : ℕ → ℕ, AuxNs5212 G ∧ MvpolyComplexCardStruct G

structure MvpolyComplexAevalStruct : Prop where
  pure {Γ : AuxStruct121} (p : Γ.P → Prop) : AuxNs111 Γ fun π _ => p π
  not {Γ R} : AuxNs111 Γ R → AuxNs111 Γ fun π x => ¬R π x
  and {Γ R S} : AuxNs111 Γ R → AuxNs111 Γ S → AuxNs111 Γ fun π x => R π x ∧ S π x
  or {Γ R S} : AuxNs111 Γ R → AuxNs111 Γ S → AuxNs111 Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : AuxNs111 Γ R → AuxNs111 Γ S → AuxNs111 Γ fun π x => R π x → S π x
  iff {Γ R S} : AuxNs111 Γ R → AuxNs111 Γ S → AuxNs111 Γ fun π x => R π x ↔ S π x
  fld_1068 {Γ : AuxStruct121} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : AuxNs1384 J → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → AuxNs111 Γ fun π x => ∀ j, R π x j
  fld_1718 {Γ : AuxStruct121} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : AuxNs1384 J → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → AuxNs111 Γ fun π x => ∃ j, R π x j
  fld_994 {Γ : AuxStruct121} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : AuxNs5212 n → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), AuxNs5212 j → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → AuxNs111 Γ fun π x => ∀ j ≤ n π, R π x j
  fld_1824 {Γ : AuxStruct121} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : AuxNs5212 n → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), AuxNs5212 j → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → AuxNs111 Γ fun π x => ∃ j ≤ n π, R π x j
  fld_2082 {Γ : AuxStruct121} {Y W r h} {R : ∀ π x, Y π x → Prop} : (AuxNs111 (Γ.aux_sym_373 W) fun π x => ∃ a, r π x.1 a x.2) →
    (AuxNs111 (Γ.ext Y W r h) fun π x => R π x.1 x.2) → AuxNs111 Γ fun π x => ∃ a, R π x a
  complex_fld_10 {Γ : AuxStruct121} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (AuxNs111 (Γ.aux_sym_373 W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      AuxNs111 (Γ.ext Y W r h) fun π x => R π x.1 x.2
  complex_fld_20 {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), AuxNs3301 Γ' (fun π => W (ρ.par π)) a →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → AuxNs111 Γ fun π x => ∃ a, R π x a
  complex_fld_5 {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), AuxNs3301 Γ' (fun π => W (ρ.par π)) a →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → AuxNs111 Γ fun π x => ∀ a, R π x a
  fld_628 {Γ : AuxStruct121} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), AuxNs3931 Γ' a →
    AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → AuxNs111 Γ fun π x => ∃ a, R π x a
  fld_2540 {Γ : AuxStruct121} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), AuxNs3931 Γ' a →
    AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → AuxNs111 Γ fun π x => ∀ a, R π x a
  given {Γ : AuxStruct121} {R} {S : ∀ π x, R π x → Prop} : AuxNs111 Γ R → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), AuxNs111 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      AuxNs111 Γ fun π x => ∃ h, S π x h
  fld_28 {Γ : AuxStruct121} {R S : ∀ π, Γ.X π → Prop} : AuxNs111 Γ R → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → AuxNs111 Γ' fun π x => S (ρ.par π) (ρ.pt x)) → AuxNs111 Γ fun π x => R π x ∧ S π x
  var {Γ : AuxStruct121} (W : Γ.P → Type) : AuxNs3301 (Γ.aux_sym_373 W) W fun _ x => x.2
  zero {Γ : AuxStruct121} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (AuxNs5212 fun π => aux_sym_5460 (p π)) →
    AuxNs111 (Γ.aux_sym_373 W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) → AuxNs3301 Γ W a → AuxNs111 Γ fun π x => R π x (a π x)
  aux_sym_1626 {P : Type} [AuxNs32 P] {V : P → Type} {R} : complexDef_57 V R → ∀ π y y', aux_sym_7859 y y' → R π y → R π y'

structure MvpolyMatrixDetStruct2 : Prop where
  graph {Γ : AuxStruct121} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), AuxNs3931 Γ' a →
    AuxNs111 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → AuxNs3931 Γ φ
  eq {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs111 Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs111 Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : AuxNs3931 Γ fun _ _ => 0
  one {Γ} : AuxNs3931 Γ fun _ _ => 1
  nat {Γ : AuxStruct121} {n : Γ.P → ℕ} : AuxNs5212 n → AuxNs3931 Γ fun π _ => n π
  int {Γ : AuxStruct121} {n : Γ.P → ℤ} : AuxNs5212 n → AuxNs3931 Γ fun π _ => n π
  add {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs3931 Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs3931 Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : AuxNs3931 Γ φ → AuxNs3931 Γ fun π x => -φ π x
  mul {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs3931 Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : AuxNs3931 Γ φ → AuxNs3931 Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : AuxNs3931 Γ φ → AuxNs3931 Γ ψ → AuxNs3931 Γ fun π x => φ π x / ψ π x
  pow {Γ : AuxStruct121} {φ} {n : Γ.P → ℕ} : AuxNs3931 Γ φ → AuxNs5212 n → AuxNs3931 Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : AuxNs111 Γ R → AuxNs3931 Γ φ → AuxNs3931 Γ ψ →
    AuxNs3931 Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : AuxStruct121} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (AuxNs5212 fun π => (s π).card) →
    (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → AuxNs3931 Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : AuxStruct121} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (AuxNs5212 fun π => (s π).card) →
    (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → AuxNs3931 Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : AuxStruct121} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : AuxNs5212 n →
    (AuxNs3301 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → AuxNs3931 Γ fun π x => (M π x).det
  aeval {Γ : AuxStruct121} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (AuxNs5212 fun π => aux_sym_5460 (p π)) → AuxNs3301 Γ W a →
    AuxNs3931 Γ fun π x => aeval (a π x) (p π)
  elim {Γ : AuxStruct121} {W W' : Γ.P → Type} {a a'} : AuxNs3301 Γ W a → AuxNs3301 Γ W' a' →
    AuxNs3301 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : AuxStruct121} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : AuxNs1384 I → AuxNs1384 J →
    (AuxNs3301 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → AuxNs111 Γ fun π x => LinearIndependent ℂ (a π x)

def complexDef_638 : Prop := ∀ (Γ : AuxStruct121) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), AuxNs3931 Γ' a → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, AuxNs5212 c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def AuxNs141 : Prop := ∀ (P : Type) [AuxNs32 P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), AuxNs1384 κ →
  complexDef_57 V R → ∃ c : P → ℕ, AuxNs5212 c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, aux_sym_5460 p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def auxDef_9651 : Prop := AuxNs210 → aux_decl_904 → listDef_5
def auxDef_13115 : Prop := AuxNs210 → aux_decl_904
def auxDef_4809 : Prop := AuxNs210 → aux_decl_904 → listDef_5 → auxDef_10232
def auxDef_12469 : Prop := AuxNs210 → aux_decl_904 → auxDef_10232 → AuxNs2684
def AuxNs1850 : Prop := AuxNs210 → listDef_5 → auxDef_10232 → AuxNs2684 → auxDef_218
def AuxNs2313 : Prop := AuxNs210 → listDef_5 → auxDef_218 → AuxNs255
def auxDef_7107 : Prop := AuxNs210 → aux_decl_493
def AuxNs3396 : Prop := AuxNs210 → aux_decl_904 → aux_decl_493 → listDef_5 → auxDef_218 → AuxNs255 → AuxNs36
def auxDef_6080 : Prop := AuxNs210 → aux_decl_493 → auxDef_218 → auxDef_13715
def auxDef_5017 : Prop := aux_decl_904 → aux_decl_493 → auxDef_13715 → MvpolyComplexAevalStruct
def auxDef_3922 : Prop := AuxNs210 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2
def auxDef_3898 : Prop := AuxNs210 → aux_decl_493 → AuxNs36 → auxDef_13715 → MvpolyComplexAevalStruct → complexDef_638
def auxDef_6894 : Prop := AuxNs210 → aux_decl_493 → AuxNs36 → auxDef_13715 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → AuxNs141

end aux_sym_5167.aux_sym_7037
