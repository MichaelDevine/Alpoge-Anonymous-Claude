import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
import Proofs.Galois.GaloisIntermediateFieldValuationDefs
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable Module AuxNs6291
open scoped Classical

section
variable {k : Type} [Field k]

def AuxNs306 (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : AuxNs44, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (aux_decl_83 y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def aux_sym_23 (i : ℕ) : k := if i < 2 * r then x i else 0

def aux_sym_4546 : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def AuxNs11 (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * aux_decl_83 1 x j = 0 ∨
  AuxNs306 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * aux_decl_83 1 x j ^ n)) fun u =>
    if u % 2 = 0 then aux_sym_23 r x u / x (2 * i) else aux_decl_83 1 (aux_sym_23 r x) (u / 2) / aux_decl_83 1 x j

def auxDef_55 (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  AuxNs306 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else aux_sym_23 r x u / x (2 * l + 1)

end

def aux_decl_389 (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  aux_sym_181 fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List AuxNs44) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, auxDef_258 E fun i => if i < 2 * r then x i else y i

def complexListDef_7 (E : List AuxNs44) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : AuxNs44), encode p ≤ N ∧
  (∃ τ, p.val (aux_decl_83 τ γ) ≠ 0) ∧ ∀ τ, p.val (aux_decl_83 τ γ) ≠ 0 → ∃ x, Proj E r x ∧ aux_sym_4546 r x ∧ auxDef_55 r x n N γ τ

def auxDef_1818 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), AuxNs311 L τ → p L Ω τ

structure RingHomStruct3 : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → AuxNs306 N y z → AuxNs306 N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : AuxNs306 N (σ y) (σ ∘ z) ↔ AuxNs306 N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, AuxNs306 N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : AuxNs306 N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def complexDef_653 : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), aux_sym_4546 r x → (∃ n N, AuxNs11 r x m n N) ∨ ¬auxDef_1818 fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, aux_sym_7859 (aux_sym_23 r x) x' → aux_decl_389 L τ (fun i : Fin r => x' (2 * i + 1)) ≤ aux_decl_389 L τ fun i : Fin r => x' (2 * i)

def algHomDef_127 : Prop := auxDef_1818 fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), aux_sym_4546 r x →
  aux_decl_389 L τ (fun i : Fin r => x (2 * i)) < aux_decl_389 L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), auxDef_55 r x n N (fun i => algebraMap L Ω (γ i)) τ

def algHomDef_211 : Prop := auxDef_1818 fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), aux_sym_4546 r x →
  auxDef_55 r x n N (fun i => algebraMap L Ω (γ i)) τ →
    aux_decl_389 L τ (fun i : Fin r => x (2 * i)) < aux_decl_389 L τ fun i : Fin r => x (2 * i + 1)

def AuxNs122 : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, AuxNs311 L τ ∧ ∀ i, γ i ∈ L

structure AuxNs2506 : Prop where
  proj : AuxNs344 fun (a : List AuxNs44 × ℕ) x => Proj a.1 a.2 x
  aux_sym_4525 : AuxNs344 fun (r : ℕ) x => aux_sym_4546 r x
  pos : AuxNs344 fun (a : ℕ × ℕ × ℕ × ℕ) x => AuxNs11 a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ aux_sym_4546 a.2.1 x ∧
    auxDef_55 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  list_fld : AuxNs344 fun (a : List AuxNs44 × ℕ × ℕ × ℕ) _ => complexListDef_7 a.1 a.2.1 a.2.2.1 a.2.2.2

def complexListDef_6 : Prop := ∀ (E : List AuxNs44) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → aux_sym_4546 r x →
  ∃ n N, AuxNs11 r x m n N ∨ complexListDef_7 E r n N

def subfieldComplexListDef : Prop := ∃ W : ℕ → ℕ, AuxNs5212 W ∧ ∀ (E : List AuxNs44) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), AuxNs311 L τ →
  ∀ x, Proj E r x → aux_sym_4546 r x → aux_decl_389 L τ (fun i : Fin r => x (2 * i + 1)) ≤ aux_decl_389 L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → aux_sym_4546 r x → ∃ n, AuxNs11 r x m n (W (encode E + r + m))

structure AuxNs147 (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] AuxNs147.field

section
variable {P : Type} [AuxNs32 P] (V : P → Type)

structure aux_sym_9507 (φ : ∀ π (τ : AuxNs147 (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : AuxNs147 (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  aux_sym_8752 : AuxNs3931 ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def auxDef_8412 (I : P → Type) (φ : ∀ π (τ : AuxNs147 (V π)), I π → τ.k) : Prop :=
  AuxNs1384 I ∧ aux_sym_9507 (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def aux_sym_87 (f : ∀ π, AuxNs147 (V π) → ℝ) : Prop := ∃ I J S T, auxDef_8412 V I S ∧ auxDef_8412 V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def AuxNs3956 (f : ∀ π, AuxNs147 (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, AuxNs5212 n ∧ auxDef_8412 V I S ∧ auxDef_8412 V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def AuxNs397 {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def auxDef_8058 {P : Type} [AuxNs32 P] (J : P → Type) (p : ∀ (P' : Type) [AuxNs32 P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [AuxNs32 P'] (ρ : P' → P), AuxNs5212 ρ → ∀ j, p P' ρ j

structure aux_decl_1014 : Prop where
  pull {P P' : Type} [AuxNs32 P] [AuxNs32 P'] {V : P → Type} {φ} {ρ : P' → P} : aux_sym_9507 V φ → AuxNs5212 ρ →
    aux_sym_9507 (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [AuxNs32 P] {V : P → Type} (a : ∀ π, V π) : aux_sym_9507 V fun π τ => τ.φ (a π)
  nat {P : Type} [AuxNs32 P] {V : P → Type} {n : P → ℕ} : AuxNs5212 n → aux_sym_9507 V fun π _ => n π
  zero {P : Type} [AuxNs32 P] {V : P → Type} : aux_sym_9507 V fun _ _ => 0
  one {P : Type} [AuxNs32 P] {V : P → Type} : aux_sym_9507 V fun _ _ => 1
  add {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_9507 V f → aux_sym_9507 V g → aux_sym_9507 V fun π τ => f π τ + g π τ
  sub {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_9507 V f → aux_sym_9507 V g → aux_sym_9507 V fun π τ => f π τ - g π τ
  mul {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_9507 V f → aux_sym_9507 V g → aux_sym_9507 V fun π τ => f π τ * g π τ
  div {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_9507 V f → aux_sym_9507 V g → aux_sym_9507 V fun π τ => f π τ / g π τ
  pow {P : Type} [AuxNs32 P] {V : P → Type} {f} {n : P → ℕ} : aux_sym_9507 V f → AuxNs5212 n → aux_sym_9507 V fun π τ => f π τ ^ n π
  cases {P : Type} [AuxNs32 P] {V : P → Type} {f : ∀ π (τ : AuxNs147 (V π)), τ.k} (p : P → Prop) :
    (aux_sym_9507 (fun π : {π // p π} => V π.1) fun π => f π.1) → (aux_sym_9507 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → aux_sym_9507 V f
  elim {P : Type} [AuxNs32 P] {V I J : P → Type} {f : ∀ π (τ : AuxNs147 (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (auxDef_8058 I fun _ _ ρ i => aux_sym_9507 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (auxDef_8058 J fun _ _ ρ i => aux_sym_9507 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → aux_sym_9507 V fun π τ => f π τ (j π)
  ite {P : Type} [AuxNs32 P] {V I : P → Type} {S f g} : auxDef_8412 V I S → aux_sym_9507 V f → aux_sym_9507 V g →
    aux_sym_9507 V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [AuxNs32 P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : auxDef_8412 V I S → aux_sym_9507 V fun π τ => ∏ i, S π τ i
  det {P : Type} [AuxNs32 P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : AuxNs147 (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    AuxNs5212 n → (auxDef_8058 (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      aux_sym_9507 (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → aux_sym_9507 V fun π τ => (M π τ).det

structure aux_decl_504 : Prop where
  pull {P P' : Type} [AuxNs32 P] [AuxNs32 P'] {V : P → Type} {f} {ρ : P' → P} : aux_sym_87 V f → AuxNs5212 ρ →
    aux_sym_87 (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [AuxNs32 P] {V : P → Type} {f} : aux_sym_9507 V f → aux_sym_87 V fun π τ => τ.v (f π τ)
  zero {P : Type} [AuxNs32 P] {V : P → Type} : aux_sym_87 V fun _ _ => 0
  one {P : Type} [AuxNs32 P] {V : P → Type} : aux_sym_87 V fun _ _ => 1
  mul {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_87 V f → aux_sym_87 V g → aux_sym_87 V fun π τ => f π τ * g π τ
  inv {P : Type} [AuxNs32 P] {V : P → Type} {f} : aux_sym_87 V f → aux_sym_87 V fun π τ => (f π τ)⁻¹
  pow {P : Type} [AuxNs32 P] {V : P → Type} {f} {n : P → ℕ} : aux_sym_87 V f → AuxNs5212 n → aux_sym_87 V fun π τ => f π τ ^ n π
  max {P : Type} [AuxNs32 P] {V : P → Type} {f g} : aux_sym_87 V f → aux_sym_87 V g → aux_sym_87 V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [AuxNs32 P] {V I J : P → Type} {f : ∀ π, AuxNs147 (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (auxDef_8058 I fun _ _ ρ i => aux_sym_87 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (auxDef_8058 J fun _ _ ρ i => aux_sym_87 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → aux_sym_87 V fun π τ => f π τ (j π)
  many {P : Type} [AuxNs32 P] {V I : P → Type} {f : ∀ π, AuxNs147 (V π) → I π → ℝ} : AuxNs1384 I →
    (auxDef_8058 I fun _ _ ρ i => aux_sym_87 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (aux_sym_87 V fun π τ => ⨆ i, f π τ i) ∧
      (aux_sym_87 V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), aux_sym_87 V fun π τ => ∏ i ∈ s π, f π τ i

structure aux_decl_838 : Prop where
  pull {P P' : Type} [AuxNs32 P] [AuxNs32 P'] {V : P → Type} {f} {ρ : P' → P} : AuxNs3956 V f → AuxNs5212 ρ →
    AuxNs3956 (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [AuxNs32 P] {V : P → Type} {f} : aux_sym_87 V f → AuxNs3956 V fun π τ => Real.log (f π τ)
  zero {P : Type} [AuxNs32 P] {V : P → Type} : AuxNs3956 V fun _ _ => 0
  add {P : Type} [AuxNs32 P] {V : P → Type} {f g} : AuxNs3956 V f → AuxNs3956 V g → AuxNs3956 V fun π τ => f π τ + g π τ
  sub {P : Type} [AuxNs32 P] {V : P → Type} {f g} : AuxNs3956 V f → AuxNs3956 V g → AuxNs3956 V fun π τ => f π τ - g π τ
  neg {P : Type} [AuxNs32 P] {V : P → Type} {f} : AuxNs3956 V f → AuxNs3956 V fun π τ => -f π τ
  smul {P : Type} [AuxNs32 P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : AuxNs3956 V f → AuxNs5212 c → AuxNs5212 n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → AuxNs3956 V fun π τ => c π * f π τ
  max {P : Type} [AuxNs32 P] {V : P → Type} {f g} : AuxNs3956 V f → AuxNs3956 V g → AuxNs3956 V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [AuxNs32 P] {V : P → Type} {f g} : AuxNs3956 V f → AuxNs3956 V g → AuxNs3956 V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [AuxNs32 P] {V I : P → Type} {f : ∀ π, AuxNs147 (V π) → I π → ℝ} : AuxNs1384 I →
    (auxDef_8058 I fun _ _ ρ i => AuxNs3956 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → AuxNs3956 V fun π τ => ⨅ i, f π τ i

def auxDef_1532 : Prop := AuxNs210 → aux_decl_493 → RingHomStruct3
def auxDef_2289 : Prop := AuxNs2638 → ValuationNormNnrealStruct → RingHomStruct3 → algHomDef_127
def auxDef_5535 : Prop := AuxNs2638 → ValuationNormNnrealStruct → RingHomStruct3 → algHomDef_211
def auxDef_11073 : Prop := AuxNs122
def auxDef_11624 : Prop := AuxNs210 → auxDef_218 → AuxNs2506
def auxDef_9753 : Prop := AuxNs210 → aux_decl_904 → AuxNs36 → RingHomStruct3 → complexDef_653 → algHomDef_127 → AuxNs2506 → complexListDef_6
def auxDef_2540 : Prop := AuxNs210 → aux_decl_904 → aux_decl_493 → auxDef_218 → AuxNs255 → RingHomStruct3 → algHomDef_211 → AuxNs122 → AuxNs2506 →
  complexListDef_6 → subfieldComplexListDef
def auxDef_12224 : Prop := MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → aux_decl_1014
def auxDef_5689 : Prop := aux_decl_1014 → aux_decl_504
def auxDef_7290 : Prop := aux_decl_1014 → aux_decl_504 → aux_decl_838

end aux_sym_5167.aux_sym_7037
