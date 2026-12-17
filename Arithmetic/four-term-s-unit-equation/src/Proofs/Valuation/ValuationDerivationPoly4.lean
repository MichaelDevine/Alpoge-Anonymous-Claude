import Mathlib

noncomputable section
namespace aux_sym_5167.AuxNs3564
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def aux_sym_6360 (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def aux_sym_9748 (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure aux_sym_49 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure aux_sym_348 (D : Derivation K F F) where
  aux_sym_6643 : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : aux_sym_6643 p < 1
  aux_sym_4058 : ∀ g, aux_sym_9748 (aux_sym_6643 g) = 0
  size : ∀ d g, aux_sym_6360 (w d g) = aux_sym_6360 (aux_sym_6643 g)
  const : ∀ d (c : K), aux_sym_9748 (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, aux_sym_6643 g = aux_sym_6643 (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | aux_sym_9748 (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, aux_sym_9748 (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, aux_sym_6643 (g - algebraMap K F c) < 1
  aux_sym_1668 : aux_sym_49 p aux_sym_6643 δ0
  ap : ∀ d, aux_sym_49 p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, aux_sym_6643 (δ d g - δ0 g - φ * D g) ≤ aux_sym_6643 p * aux_sym_6643 g

variable {p K F} {D : Derivation K F F}

def aux_sym_348.aux_sym_309 (S : aux_sym_348 p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.aux_sym_6643 (Polynomial.aeval s P) =
      P.support.sup fun n => S.aux_sym_6643 (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.aux_sym_6643 (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.aux_sym_6643 g

def aux_sym_348.aux_sym_311 (S : aux_sym_348 p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ aux_sym_9748 (S.w d g)

def aux_sym_348.AuxNs329 (S : aux_sym_348 p K F D) (aux_sym_10853 : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, aux_sym_6360 (u g) = 0) ∧ (∀ c : K, aux_sym_9748 (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (u g) → n ≤ aux_sym_9748 (u (D g))) ∧ n - 1 ≤ aux_sym_9748 (u (D g)) - aux_sym_9748 (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ aux_sym_10853, aux_sym_9748 (S.w d g) = aux_sym_9748 (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (aux_sym_10853 : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → aux_sym_348 p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).aux_sym_311 base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).AuxNs329 (aux_sym_10853 ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ aux_sym_10853 ((S e.1).δ e.2), aux_sym_9748 ((S e'.1).w e'.2 g) = -aux_sym_9748 ((S e.1).w e.2 g) ∧
      aux_sym_6360 ((S e'.1).w e'.2 g) = aux_sym_6360 ((S e.1).w e.2 g) - len * aux_sym_9748 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.subalgebra_aux {base : Set F} {aux_sym_10853 : (F → F) → Set F} (C : Complex p K F D base aux_sym_10853)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  aux_sym_1762 : ∀ x, (C.S x).aux_sym_309
  top : (C.S C.root).AuxNs329 (aux_sym_10853 ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  fld_1971 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ aux_sym_9748 ((C.S x).w d g))

def auxDef_1897 (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def primeNormDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def AuxNs36 : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (aux_sym_10853 : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (aux_sym_10853 δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base aux_sym_10853,
      Nonempty (C.subalgebra_aux (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def AuxNs3396 : Prop := primeNormDef_2 → AuxNs36

def valuationPrimeFinsetDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → aux_sym_49 p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def valuationPrimeDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → aux_sym_49 p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def auxDef_7677 : Prop := valuationPrimeFinsetDef ∧ valuationPrimeDef

end aux_sym_5167.AuxNs3564
