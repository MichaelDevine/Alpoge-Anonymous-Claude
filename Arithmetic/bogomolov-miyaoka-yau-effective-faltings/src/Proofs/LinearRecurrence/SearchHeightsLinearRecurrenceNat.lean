import Proofs.PolynomialRings.SchemeSettingSearchProcedure
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

variable {α β : Type} [Primcodable α] [Primcodable β]

def LinearRecurrenceNatNs6 (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → SearchProcedure, Computable c ∧ ∀ a, (c a).val X = p a

def coreArithmeticDef_1216 (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def IsLinearRecurrenceExistsPred2 (E : List SearchProcedure) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (coreArithmeticDef_1216 x y) = 0

def LinearRecurrenceNs10 (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List SearchProcedure, Computable E ∧ ∀ a x, R a x ↔ IsLinearRecurrenceExistsPred2 (E a) x

def SchemesCurvesNs14 (R : α → (ℕ → ℂ) → Prop) : Prop := LinearRecurrenceNs10 R ∧ LinearRecurrenceNs10 fun a x => ¬ R a x

def LinearRecurrenceNs8 (φ : α → (ℕ → ℂ) → ℂ) : Prop := LinearRecurrenceNs10 fun a x => x 0 = φ a fun i => x (i + 1)

def IsComputableExistsPred12 {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : SearchProcedure) : ℕ := (c.map fun m => m.2.length + 1).sum

def computable_eq_lem_6 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def IsCoreArithmeticExistsPred22 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def ArtinGaloisNs1996 (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure MvpolyPolyStruct146 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : LinearRecurrenceNatNs6 p → Computable f → LinearRecurrenceNatNs6 fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → LinearRecurrenceNatNs6 fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → LinearRecurrenceNatNs6 fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : LinearRecurrenceNatNs6 p → LinearRecurrenceNatNs6 q → LinearRecurrenceNatNs6 fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : LinearRecurrenceNatNs6 p → LinearRecurrenceNatNs6 q → LinearRecurrenceNatNs6 fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : LinearRecurrenceNatNs6 p → LinearRecurrenceNatNs6 q → LinearRecurrenceNatNs6 fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → LinearRecurrenceNatNs6 p → LinearRecurrenceNatNs6 q →
    LinearRecurrenceNatNs6 fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → LinearRecurrenceNatNs6 p →
    LinearRecurrenceNatNs6 fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → LinearRecurrenceNatNs6 p →
    LinearRecurrenceNatNs6 fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : LinearRecurrenceNatNs6 p → LinearRecurrenceNatNs6 q →
    LinearRecurrenceNatNs6 fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → LinearRecurrenceNatNs6 p →
    LinearRecurrenceNatNs6 fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : LinearRecurrenceNatNs6 p → ComputablePred fun a => p a = 0
  deriv : Computable₂ SearchProcedure.tendsto_exists_lem
  size : Computable size
  bounded {τ : Type} (c : SearchProcedure) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → Bounded2 (SearchHeights.size c) (c.val v)
  enumerate : ∃ l : ℕ → List SearchProcedure, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure LinearRecurrenceNs44 : Prop where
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
  prop_fld_2252 {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  IsLinearRecurrenceIffPred {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure CombinatoricsGraphNs810 : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → IsComputableExistsPred12 fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : IsComputableExistsPred12 e → IsComputableExistsPred12 e' →
      IsComputableExistsPred12 fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → IsComputableExistsPred12 e → IsComputableExistsPred12 fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : IsComputableExistsPred12 e → Computable f → IsComputableExistsPred12 fun c => e (f c)

structure ComputableStruct8 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : LinearRecurrenceNs10 R → Computable f →
    Computable v → LinearRecurrenceNs10 fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → LinearRecurrenceNs10 fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : LinearRecurrenceNatNs6 p → SchemesCurvesNs14 fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : LinearRecurrenceNs10 R → LinearRecurrenceNs10 S → LinearRecurrenceNs10 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : LinearRecurrenceNs10 R → LinearRecurrenceNs10 S → LinearRecurrenceNs10 fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : LinearRecurrenceNs10 R → Computable l →
    LinearRecurrenceNs10 fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : LinearRecurrenceNs10 R → Computable l →
    LinearRecurrenceNs10 fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (LinearRecurrenceNs10 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → LinearRecurrenceNs10 fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : LinearRecurrenceNs10 R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure ComputableComputableStruct : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : LinearRecurrenceNs8 φ → Computable f →
    Computable v → LinearRecurrenceNs8 fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → LinearRecurrenceNs8 fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → LinearRecurrenceNs8 fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → SearchProcedure} {φ : α × ℕ → _} : Computable c → LinearRecurrenceNs8 φ →
    LinearRecurrenceNs8 fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ → LinearRecurrenceNs8 fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ → LinearRecurrenceNs8 fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ → LinearRecurrenceNs8 fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ → LinearRecurrenceNs8 fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : LinearRecurrenceNs8 φ → Computable n → LinearRecurrenceNs8 fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ →
    LinearRecurrenceNs8 fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ →
    LinearRecurrenceNs8 fun (p : α × ℕ) x => computable_eq_lem_6 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → LinearRecurrenceNs8 ψ →
    LinearRecurrenceNs8 fun (p : α × ℕ) x => IsCoreArithmeticExistsPred22 (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : LinearRecurrenceNs8 φ → Computable l →
    LinearRecurrenceNs8 fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : LinearRecurrenceNs8 φ → Computable l →
    LinearRecurrenceNs8 fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → LinearRecurrenceNs8 φ →
    LinearRecurrenceNs8 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  IsCoreArithmeticMemPred22 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : IsComputableExistsPred12 e → LinearRecurrenceNs8 φ →
      (LinearRecurrenceNs8 fun a x => ∑ i, φ (a, e a i) x) ∧ LinearRecurrenceNs8 fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : LinearRecurrenceNs8 φ → LinearRecurrenceNs8 ψ → SchemesCurvesNs14 fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : SchemesCurvesNs14 R → SchemesCurvesNs14 fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : SchemesCurvesNs14 R → SchemesCurvesNs14 S → SchemesCurvesNs14 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : SchemesCurvesNs14 R → SchemesCurvesNs14 S → SchemesCurvesNs14 fun a x => R a x ∨ S a x
  computable_fld_4 {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : SchemesCurvesNs14 R → Computable l →
    (SchemesCurvesNs14 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ SchemesCurvesNs14 fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : SchemesCurvesNs14 R → Computable n →
    (SchemesCurvesNs14 fun a x => ∀ i < n a, R (a, i) x) ∧ SchemesCurvesNs14 fun a x => ∃ i < n a, R (a, i) x
  prop_fld_978 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : IsComputableExistsPred12 e → LinearRecurrenceNs10 R →
      (LinearRecurrenceNs10 fun a x => ∀ i, R (a, e a i) x) ∧ LinearRecurrenceNs10 fun a x => ∃ i, R (a, e a i) x

def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ (E : List SearchProcedure) (T : List ℕ), (∀ x, IsLinearRecurrenceExistsPred2 E x → ¬ ArtinGaloisNs1996 T x) →
  ∃ D : SearchProcedure, D.val (IsCoreArithmeticExistsPred22 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, IsLinearRecurrenceExistsPred2 E x → D.val (IsCoreArithmeticExistsPred22 T x) = 0

def ComputableStruct2 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), LinearRecurrenceNs10 R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ ArtinGaloisNs1996 (T a) x

def PolynomialRingsNs2128 : Prop := IsMvpolyPolyDerivIffPred → LinearRecurrenceNs44 → MvpolyPolyStruct146

def PolynomialRingsComputabilityNs : Prop := IsMvpolyPolyDerivIffPred → MvpolyPolyStruct146 → ComputableStruct8

def PolynomialRingsNs2246 : Prop := IsMvpolyPolyDerivIffPred → MvpolyPolyStruct146 → ComputableStruct8 → ComputableComputableStruct

def PolynomialRingsNs836 : Prop := IsMvpolyPolyDerivIffPred → IsMvpolyPolyLogHeightExistsPred

def PolynomialRingsNs1288 : Prop := IsMvpolyPolyDerivIffPred → MvpolyPolyStruct146 → LinearRecurrenceNs44 → ComputableStruct8 → ComputableComputableStruct → IsMvpolyPolyLogHeightExistsPred → ComputableStruct2

end Arithmetic2.SearchHeights
