import Proofs.Valuation.ValuationDerivationPoly4

noncomputable section
namespace aux_sym_5167.AuxNs899
open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def aux_sym_9762 (u : Valuation F Γ) : Prop := (∀ g, aux_sym_6360 (u g) = 0) ∧ ∀ c : K, aux_sym_9748 (u (algebraMap K F c)) = 0

variable {K}
structure aux_decl_37 (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, aux_sym_9762 K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, aux_sym_9762 K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def AuxNs3697 (p : ℕ) (K : Type) [Field K] [Algebra K F] (aux_sym_10853 : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ aux_sym_10853, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def AuxNs451 (S : aux_sym_348 p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.aux_sym_6643 (aux_sym_9748 (S.w d g) * algebraMap K F c) ≤ S.aux_sym_6643 (D g / g) ∧
  ∀ κ : K, S.aux_sym_6643 (D g / g - algebraMap K F κ) < S.aux_sym_6643 (algebraMap K F κ) →
    S.aux_sym_6643 (aux_sym_9748 (S.w d g) * algebraMap K F c) = S.aux_sym_6643 (algebraMap K F κ)

structure Core {base : Set F} {aux_sym_10853 : (F → F) → Set F} (C : Complex p K F D base aux_sym_10853) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  aux_sym_7863 : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ AuxNs451 (C.S e.1) e.2 ∧ ∃ b, e.2 = aux_sym_7863 e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, aux_sym_9762 K u → (∃ g ∈ base, aux_sym_9748 (u g) ≠ 0) →
    ∃ x d, AuxNs3697 p K (aux_sym_10853 ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure aux_decl_799 (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def normDef_18 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def AuxStruct101 (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def aux_sym_7570 (c a ρ : K) : Prop := (AuxStruct101 c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure AuxStruct28 (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, aux_sym_9748 (v a ρ g) = 0
  norm : ∀ a ρ (t : K), aux_sym_6360 (v a ρ (ι t)) = Real.log ‖t‖
  aux_sym_3533 : ∀ a ρ, aux_sym_7570 c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  aux_sym_1626 : ∀ a ρ b σ, aux_sym_7570 c a ρ → aux_sym_7570 c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, AuxStruct101 c a → aux_sym_9762 K (u a) ∧ aux_sym_9748 (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, aux_sym_7570 c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, AuxStruct101 c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, aux_sym_7570 c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  aux_sym_10973 : ∀ a ρ, aux_sym_7570 c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure AuxStruct121 (D : Derivation K F F) (z : F) (c : K) extends AuxStruct28 D z c where
  δ : K → F → F
  ap : ∀ a ρ, aux_sym_7570 c a ρ → aux_sym_49 p (v a ρ) (δ a)
  aux_sym_2745 : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, aux_sym_7570 c a ρ → aux_sym_7570 c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  aux_sym_545 : ∀ a b g, AuxStruct101 c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, AuxStruct101 c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def AuxStruct121.Germ {D : Derivation K F F} {z : F} {c : K} (H : AuxStruct121 l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, aux_sym_7570 c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      aux_sym_6360 (H.v 0 ρ g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * Real.log ‖if b then ρ else c / ρ‖

def AuxStruct121.auxDef_11277 {D : Derivation K F F} {z : F} {c : K} (H : AuxStruct121 l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure AuxStruct20 (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → aux_sym_348 p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, AuxStruct121 l D (z i) (c i)
  aux_sym_2072 : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective aux_sym_2072
  aux_sym_1139 : ∀ i b, (b = false → c i ≠ 0) → ∃ e, aux_sym_2072 e = (i, b)
  germ : ∀ e, (H (aux_sym_2072 e).1).Germ (aux_sym_2072 e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (aux_sym_2072 e).1).δ 0
  fld_2262 : ∀ i, (H i).auxDef_11277
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (aux_sym_2072 ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (aux_sym_2072 ⟨y, d⟩).1 = (aux_sym_2072 ⟨y', d'⟩).1) root x
  aux_sym_3750 : ∀ g : F, {i | ∃ a, AuxStruct101 (c i) a ∧ aux_sym_9748 ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, aux_sym_9762 K u → (∃ g, aux_sym_9748 (u g) ≠ 0) → ∃ i a, AuxStruct101 (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure AuxNs454 (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def aux_decl_367 (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure AuxStruct28.AuxNs1035 {D : Derivation K F F} {z : F} {c : K} (H : AuxStruct28 D z c) (η : F) : Prop where
  small : ∀ a ρ, aux_sym_7570 c a ρ → H.v a ρ η < 1
  value : ∀ a, AuxStruct101 c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), AuxStruct101 c a → aux_sym_9762 K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def AuxNs3358 (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ aux_decl_367 z c η ∧ aeval z P / (g * aeval z Q) ∈ aux_decl_367 z c η
def AuxNs5212 (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end aux_sym_5167.AuxNs899
