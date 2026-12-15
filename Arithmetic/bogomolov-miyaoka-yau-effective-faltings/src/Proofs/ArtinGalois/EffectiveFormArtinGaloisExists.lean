import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs54

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

def IsArtinGaloisExistsPred18 : Prop := ∀ E : ℕ → List SearchProcedure, (∀ N, ∃ x, ∀ i ≤ N, IsLinearRecurrenceExistsPred2 (E i) x) → ∃ x, ∀ i, IsLinearRecurrenceExistsPred2 (E i) x

structure IsConvexMeasureIffPred20 : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, CombinatoricsGraphNs772 x x'
  shadow (E : List SearchProcedure) (x x' : ℕ → ℂ) : CombinatoricsGraphNs772 x x' → IsLinearRecurrenceExistsPred2 E x → IsLinearRecurrenceExistsPred2 E x'
  witness (E : List SearchProcedure) (x : ℕ → ℂ) : IsLinearRecurrenceExistsPred2 E x → ∃ y, (∀ c ∈ E, c.val (coreArithmeticDef_1216 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : CombinatoricsGraphNs772 x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → CombinatoricsGraphNs772 (computable_eq_lem_6 t x) (computable_eq_lem_6 t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : SearchProcedure, p.val (computable_eq_lem_6 t x) = 0 ∧ ∃ t', p.val (computable_eq_lem_6 t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def IsArtinGaloisExistsPred408 : Prop := ∀ (E : List SearchProcedure) (x : ℕ → ℂ), ¬IsLinearRecurrenceExistsPred2 E x → ∃ (A : List SearchProcedure) (d : SearchProcedure),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬IsLinearRecurrenceExistsPred2 E x'

def MatrixLinearNs1024 : Prop := ∀ (E : List SearchProcedure) (x : ℕ → ℂ), IsLinearRecurrenceExistsPred2 E x → ∃ (A w r : List SearchProcedure) (d : SearchProcedure) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (coreArithmeticDef_1216 x' fun i => (r.getD i []).val (computable_eq_lem_6 θ x') / d.val x') = 0

def MvpolyPolyFinrankStruct : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), LinearRecurrenceNs10 R →
  LinearRecurrenceNs10 fun a x => ¬R a x

def ArtinGaloisNs50 : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), LinearRecurrenceNs10 S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def CoreArithmeticNs12 : Prop := ∃ W : ℕ → ℕ, ArtinGaloisNs2378 W ∧ ∀ (E : List SearchProcedure) (x : ℕ → ℂ), ∃ p : SearchProcedure, encode p ≤ W (encode E) ∧
  (∃ t, p.val (computable_eq_lem_6 t x) ≠ 0) ∧ ((∀ t, IsLinearRecurrenceExistsPred2 E (computable_eq_lem_6 t x) → p.val (computable_eq_lem_6 t x) = 0) ∨
    ∀ t, ¬IsLinearRecurrenceExistsPred2 E (computable_eq_lem_6 t x) → p.val (computable_eq_lem_6 t x) = 0)

structure IsTendstoCoeffNormIffPred : Prop where
  IsCardAbsSumLePred2 (E : List SearchProcedure) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : SearchProcedure) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, ArtinGaloisNs2378 G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, ArtinGaloisNs2378 G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  sum_ne_zero_of_abs_lem (E : List SearchProcedure) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → IsLinearRecurrenceExistsPred2 E x → IsLinearRecurrenceExistsPred2 E x'
  linear_recurrence_exists_of_abs_lem (V : Type) (c : SearchProcedure) (v : ℕ → Option V) : linear_recurrence_exists_of_abs_lem (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure CardMvpolyPolyStruct (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : PolynomialRingsNs194 (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : linear_recurrence_exists_of_abs_lem p ≤ b → PolynomialRingsNs194 (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : PolynomialRingsNs194 b R → PolynomialRingsNs194 (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, PolynomialRingsNs194 b (R j)) →
    PolynomialRingsNs194 (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : PolynomialRingsNs194 b R → PolynomialRingsNs194 (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : PolynomialRingsNs194 b R → (∀ v, e v ≤ b) →
    ∃ E : List SearchProcedure, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ IsLinearRecurrenceExistsPred2 E x

def IsArtinGaloisExistsPred572 : Prop := ∃ G : ℕ → ℕ, ArtinGaloisNs2378 G ∧ CardMvpolyPolyStruct G

structure ArtinGaloisStruct68 : Prop where
  pure {Γ : ComplexAnalyticNs64} (p : Γ.P → Prop) : PolynomialRingsNs30 Γ fun π _ => p π
  not {Γ R} : PolynomialRingsNs30 Γ R → PolynomialRingsNs30 Γ fun π x => ¬R π x
  and {Γ R S} : PolynomialRingsNs30 Γ R → PolynomialRingsNs30 Γ S → PolynomialRingsNs30 Γ fun π x => R π x ∧ S π x
  or {Γ R S} : PolynomialRingsNs30 Γ R → PolynomialRingsNs30 Γ S → PolynomialRingsNs30 Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : PolynomialRingsNs30 Γ R → PolynomialRingsNs30 Γ S → PolynomialRingsNs30 Γ fun π x => R π x → S π x
  iff {Γ R S} : PolynomialRingsNs30 Γ R → PolynomialRingsNs30 Γ S → PolynomialRingsNs30 Γ fun π x => R π x ↔ S π x
  prop_fld_812 {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : FewOptimal J → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs30 Γ fun π x => ∀ j, R π x j
  prop_fld_1356 {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : FewOptimal J → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs30 Γ fun π x => ∃ j, R π x j
  prop_fld_732 {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : ArtinGaloisNs2378 n → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), ArtinGaloisNs2378 j → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs30 Γ fun π x => ∀ j ≤ n π, R π x j
  prop_fld_1444 {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : ArtinGaloisNs2378 n → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), ArtinGaloisNs2378 j → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs30 Γ fun π x => ∃ j ≤ n π, R π x j
  prop_fld_1648 {Γ : ComplexAnalyticNs64} {Y W r h} {R : ∀ π x, Y π x → Prop} : (PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => ∃ a, r π x.1 a x.2) →
    (PolynomialRingsNs30 (Γ.ext Y W r h) fun π x => R π x.1 x.2) → PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a
  prop_fld_1476 {Γ : ComplexAnalyticNs64} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      PolynomialRingsNs30 (Γ.ext Y W r h) fun π x => R π x.1 x.2
  prop_fld_2224 {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), PolynomialRingsNs1110 Γ' (fun π => W (ρ.par π)) a →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a
  prop_fld_1022 {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), PolynomialRingsNs1110 Γ' (fun π => W (ρ.par π)) a →
      PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → PolynomialRingsNs30 Γ fun π x => ∀ a, R π x a
  prop_fld_454 {Γ : ComplexAnalyticNs64} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), PolynomialRingsNs1346 Γ' a →
    PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a
  prop_fld_2034 {Γ : ComplexAnalyticNs64} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), PolynomialRingsNs1346 Γ' a →
    PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → PolynomialRingsNs30 Γ fun π x => ∀ a, R π x a
  given {Γ : ComplexAnalyticNs64} {R} {S : ∀ π x, R π x → Prop} : PolynomialRingsNs30 Γ R → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), PolynomialRingsNs30 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      PolynomialRingsNs30 Γ fun π x => ∃ h, S π x h
  prop_fld_24 {Γ : ComplexAnalyticNs64} {R S : ∀ π, Γ.X π → Prop} : PolynomialRingsNs30 Γ R → (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → PolynomialRingsNs30 Γ' fun π x => S (ρ.par π) (ρ.pt x)) → PolynomialRingsNs30 Γ fun π x => R π x ∧ S π x
  var {Γ : ComplexAnalyticNs64} (W : Γ.P → Type) : PolynomialRingsNs1110 (Γ.abelian_heights_le_lem_14 W) W fun _ x => x.2
  zero {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (p π)) →
    PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R π x.1 x.2) → PolynomialRingsNs1110 Γ W a → PolynomialRingsNs30 Γ fun π x => R π x (a π x)
  statement_type_bridge {P : Type} [PolynomialRingsNs10 P] {V : P → Type} {R} : IsPolynomialRingsEqPred78 V R → ∀ π y y', CombinatoricsGraphNs772 y y' → R π y → R π y'

structure ArtinGaloisStruct208 : Prop where
  graph {Γ : ComplexAnalyticNs64} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), PolynomialRingsNs1346 Γ' a →
    PolynomialRingsNs30 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → PolynomialRingsNs1346 Γ φ
  eq {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs30 Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs30 Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : PolynomialRingsNs1346 Γ fun _ _ => 0
  one {Γ} : PolynomialRingsNs1346 Γ fun _ _ => 1
  nat {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} : ArtinGaloisNs2378 n → PolynomialRingsNs1346 Γ fun π _ => n π
  int {Γ : ComplexAnalyticNs64} {n : Γ.P → ℤ} : ArtinGaloisNs2378 n → PolynomialRingsNs1346 Γ fun π _ => n π
  add {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs1346 Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs1346 Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ fun π x => -φ π x
  mul {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs1346 Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ → PolynomialRingsNs1346 Γ fun π x => φ π x / ψ π x
  pow {Γ : ComplexAnalyticNs64} {φ} {n : Γ.P → ℕ} : PolynomialRingsNs1346 Γ φ → ArtinGaloisNs2378 n → PolynomialRingsNs1346 Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : PolynomialRingsNs30 Γ R → PolynomialRingsNs1346 Γ φ → PolynomialRingsNs1346 Γ ψ →
    PolynomialRingsNs1346 Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (ArtinGaloisNs2378 fun π => (s π).card) →
    (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs1346 Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (ArtinGaloisNs2378 fun π => (s π).card) →
    (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → PolynomialRingsNs1346 Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : ArtinGaloisNs2378 n →
    (PolynomialRingsNs1110 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → PolynomialRingsNs1346 Γ fun π x => (M π x).det
  aeval {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (p π)) → PolynomialRingsNs1110 Γ W a →
    PolynomialRingsNs1346 Γ fun π x => aeval (a π x) (p π)
  elim {Γ : ComplexAnalyticNs64} {W W' : Γ.P → Type} {a a'} : PolynomialRingsNs1110 Γ W a → PolynomialRingsNs1110 Γ W' a' →
    PolynomialRingsNs1110 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : ComplexAnalyticNs64} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : FewOptimal I → FewOptimal J →
    (PolynomialRingsNs1110 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → PolynomialRingsNs30 Γ fun π x => LinearIndependent ℂ (a π x)

def IsNcardAbsExistsPred48 : Prop := ∀ (Γ : ComplexAnalyticNs64) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), PolynomialRingsNs1346 Γ' a → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, ArtinGaloisNs2378 c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def ArtinGaloisNs14 : Prop := ∀ (P : Type) [PolynomialRingsNs10 P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), FewOptimal κ →
  IsPolynomialRingsEqPred78 V R → ∃ c : P → ℕ, ArtinGaloisNs2378 c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, linear_recurrence_exists_of_abs_lem p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def IsArtinGaloisEqPred1486 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → IsArtinGaloisExistsPred18
def IsArtinGaloisEqPred2078 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20
def IsArtinGaloisEqPred786 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → IsArtinGaloisExistsPred18 → IsArtinGaloisExistsPred408
def IsMatrixLinearEqPred1746 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → IsArtinGaloisExistsPred408 → MatrixLinearNs1024
def AbelianHeightsNs148 : Prop := PolynomialRingsNs54 → IsArtinGaloisExistsPred18 → IsArtinGaloisExistsPred408 → MatrixLinearNs1024 → MvpolyPolyFinrankStruct
def LinearRecurrenceNs56 : Prop := PolynomialRingsNs54 → IsArtinGaloisExistsPred18 → MvpolyPolyFinrankStruct → ArtinGaloisNs50
def IsArtinGaloisEqPred1104 : Prop := PolynomialRingsNs54 → IsTendstoCoeffNormIffPred
def CoreArithmeticNs1992 : Prop := PolynomialRingsNs54 → IsConvexMeasureIffPred20 → IsTendstoCoeffNormIffPred → IsArtinGaloisExistsPred18 → MvpolyPolyFinrankStruct → ArtinGaloisNs50 → CoreArithmeticNs12
def IsArtinGaloisEqPred974 : Prop := PolynomialRingsNs54 → IsTendstoCoeffNormIffPred → MvpolyPolyFinrankStruct → IsArtinGaloisExistsPred572
def IsArtinGaloisEqPred806 : Prop := IsConvexMeasureIffPred20 → IsTendstoCoeffNormIffPred → IsArtinGaloisExistsPred572 → ArtinGaloisStruct68
def IsArtinGaloisEqPred644 : Prop := PolynomialRingsNs54 → ArtinGaloisStruct68 → ArtinGaloisStruct208
def IsArtinGaloisEqPred636 : Prop := PolynomialRingsNs54 → IsTendstoCoeffNormIffPred → CoreArithmeticNs12 → IsArtinGaloisExistsPred572 → ArtinGaloisStruct68 → IsNcardAbsExistsPred48
def IsArtinGaloisEqPred1078 : Prop := PolynomialRingsNs54 → IsTendstoCoeffNormIffPred → CoreArithmeticNs12 → IsArtinGaloisExistsPred572 → ArtinGaloisStruct68 → ArtinGaloisStruct208 → ArtinGaloisNs14

end Arithmetic2.EffectiveForm
