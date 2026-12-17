import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField12
import Proofs.MvPolynomial.MvpolyIdealComplex
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly53
import Proofs.Derivation.DerivationMvpolyPolyEq8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6287

open Filter NumberField IsDedekindDomain aux_sym_1422 aux_sym_8266 AuxNs4326
open aux_sym_2662.Z (hyp aux_sym_10665 auxDef_1609 intermediateFieldFinrankComplexDef_2)

noncomputable section

structure Base : Prop where
  aux_sym_8407 : aux_sym_10729
  aux_sym_6691 : aux_sym_7296
  aux_sym_5404 : aux_sym_1455
  aux_sym_9087 : aux_sym_6115
  aux_sym_7089 : aux_sym_6350
  aux_sym_4226 : AuxNs3085
  aux_sym_3940 : aux_sym_5200
  ext : auxDef_10730
  res : AuxNs3175
  aux_sym_3354 : algHomCardDef_3
  p1 : aux_sym_918
  p2 : aux_sym_3199
  aux_sym_838 : aux_sym_7320
  aux_sym_2364 : aux_sym_2948
  aux_sym_9678 : aux_sym_4887
  aux_sym_8663 : AuxNs4326.aux_sym_9861
  aux_sym_1726 : AuxNs4326.aux_sym_1902
  t2 : AuxNs4326.aux_sym_1183
  aux_sym_9222 : AuxNs4326.aux_sym_6445

open Classical in
def submoduleDef_101 {α : Type} (aux_sym_584 : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, aux_sym_584 i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def submoduleFinsetDef_4 {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := submoduleDef_101 (fun i => i ∈ T) fun i k => i = k

def submoduleComplexDef_30 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleDef_101 (fun i => complexDef_637 (x i)) fun i k => ∃ N, complexDef_349 N (x i) (x k)

def submoduleComplexDef_11 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleDef_101 (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, complexDef_349 N (x i) (x k)

def complexEventuallyDef {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, complexDef_349 N (x m i) (x m k)

def submoduleComplexEventuallyDef_3 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleDef_101 (fun i => ∃ c, complexDef_637 c ∧ ∀ᶠ m in hyp, x m i = c) (complexEventuallyDef x)

def submoduleComplexEventuallyDef_2 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  submoduleDef_101 (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (complexEventuallyDef x)

def aux_sym_822 {α : Type} (x : α → aux_sym_4014) : α → ℂ := fun i => (x i : ℂ)

def aux_sym_297 {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def aux_sym_5471 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) (m : ℕ) : ℕ := aux_sym_92 (aux_sym_297 x y m) + 2
def aux_decl_116 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) (m : ℕ) : ℝ := aux_decl_254 (x m) + aux_decl_254 (y m)

def eventuallyDef_7 (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), (∀ m, aux_sym_1148 (y m)) → submoduleComplexEventuallyDef_3 (fun m => aux_sym_822 (x m)) = ⊥ →
    submoduleEventuallyDef_2 y = ⊥ → ∀ᶠ m in hyp, finrankSubmoduleDef_9 (submoduleComplexDef_30 (aux_sym_822 (x m))) + finrankSubmoduleDef_9 (aux_sym_2064 (y m)) ≤ aux_sym_7125 ℚ (aux_sym_212 (aux_sym_297 x y))

def submoduleLinIndepEventuallyDef_2 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, aux_sym_7125 ℚ (aux_sym_212 (aux_sym_297 x y)) + T.card + k <
      aux_sym_7125 ℚ (aux_sym_212 (aux_sym_297 (fun m (i : T) => x m i) fun m => aux_sym_9569 b (y m))) + finrankSubmoduleDef_9 (submoduleFinsetDef_4 T ⊔ submoduleComplexDef_30 (aux_sym_822 (x m))) +
        finrankSubmoduleDef_9 (Submodule.span ℤ (Set.range b) ⊔ aux_sym_2064 (y m))

def auxDef_8310 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) : Prop :=
  0 < a + n ∧ (∀ m, aux_sym_1148 (y m)) ∧ submoduleComplexEventuallyDef_3 (fun m => aux_sym_822 (x m)) = ⊥ ∧ submoduleEventuallyDef_2 y = ⊥ ∧ submoduleLinIndepEventuallyDef_2 x y

def auxDef_1154 : Prop := ∃ c κ : ℝ, intermediateFieldFinrankComplexDef_2 c κ

open Classical in
def aux_sym_10678 : Prop :=
  ∀ (α : Type) [Fintype α] (aux_sym_584 : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → aux_sym_584 i → aux_sym_584 k) →
    (∀ v : α → ℤ, v ∈ submoduleDef_101 aux_sym_584 R ↔ ∀ i, ¬ aux_sym_584 i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ aux_sym_584 i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ aux_sym_584 i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ aux_sym_584 i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + finrankSubmoduleDef_9 (submoduleDef_101 aux_sym_584 R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ aux_sym_584 i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + finrankSubmoduleDef_9 (submoduleDef_101 aux_sym_584 R)) ∧
    ∀ T : Finset α, finrankSubmoduleDef_9 (submoduleFinsetDef_4 T) = T.card ∧
      submoduleFinsetDef_4 T ⊔ submoduleDef_101 aux_sym_584 R = submoduleDef_101 (fun i => aux_sym_584 i ∨ ∃ k ∈ T, R k i) R ∧
      finrankSubmoduleDef_9 (submoduleFinsetDef_4 T ⊓ submoduleDef_101 aux_sym_584 R) = finrankSubmoduleDef_9 (submoduleDef_101 (fun i : T => aux_sym_584 i) fun i k : T => R i k)

def AuxNs197 : Prop :=
  (∀ x : ℂ, complexDef_349 1 x x) ∧ (∀ N x y, complexDef_349 N x y → complexDef_349 N y x ∧ 1 ≤ N ∧ (complexDef_637 x ↔ complexDef_637 y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, complexDef_349 N x y → complexDef_349 M y w → ∃ K ≤ N * M, complexDef_349 K x w) ∧
  (∀ N x, {y | complexDef_349 N x y}.Finite ∧ {y | complexDef_349 N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (complexDef_637 x ↔ ∃ N, 2 ≤ N ∧ complexDef_349 N x x) ∧ (complexDef_637 x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | complexDef_349 N x x}.Finite) ∧
  (∀ (σ : aux_decl_973) (x y : aux_sym_4014) (N : ℕ), (complexDef_349 N (σ x : aux_sym_4014) (σ y : aux_sym_4014) ↔ complexDef_349 N x y) ∧
    (complexDef_637 (σ x : aux_sym_4014) ↔ complexDef_637 x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (complexEventuallyDef x) ∧
    (∀ i k, complexEventuallyDef x i k → (∃ c, complexDef_637 c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, complexDef_637 c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, submoduleComplexEventuallyDef_3 x ≤ submoduleComplexDef_30 (x m)) ∧ ∀ᶠ m in hyp, submoduleComplexEventuallyDef_2 x ≤ submoduleComplexDef_11 (x m)

def auxDef_5472 : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → aux_sym_8266.G.AuxStruct232 (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ complexDef_349 N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def aux_sym_5246 : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      aux_sym_7125 C (Sum.elim p P) + aux_sym_7125 ℚ c ≤ aux_sym_7125 C p + aux_sym_7125 ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), aux_sym_1148 y → aux_sym_1148 y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      aux_sym_7125 ℚ (Sum.elim (x ∘ f) (aux_sym_9569 b y)) = aux_sym_7125 ℚ (Sum.elim (x' ∘ f) (aux_sym_9569 b y')) ∧
        aux_sym_7125 ℚ (Sum.elim x y) = aux_sym_7125 ℚ (Sum.elim x' y')

def aux_sym_7669 : Prop :=
  (auxDef_1154 → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → aux_sym_4014) (i k : ι),
    (∀ N, ¬ complexDef_637 (P i) → complexDef_349 N (P i) (P k) → N ≤ (aux_sym_92 P + 2) ^ j) ∧
    (complexDef_637 (P i) → aux_decl_372 (P i) ≤ ((aux_sym_92 P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (aux_sym_92 P + 2) ^ j ∧ complexDef_349 N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    aux_decl_372 (aux_sym_2662.S.aux_sym_6436 l) ≤ 20 * (aux_decl_372 l + 1) ∧ aux_decl_372 l ≤ 100 * (aux_decl_372 (aux_sym_2662.S.aux_sym_6436 l) + 1)

def aux_sym_7338 : Prop := numberFieldFinrankSumDef → auxDef_1154

def auxDef_480 : Prop := Base → aux_sym_5246
def auxDef_13700 : Prop := Base → AuxNs197 → auxDef_5472 → aux_sym_7669
def auxDef_5733 : Prop := Base → aux_sym_7338

def derivationAlgHomCardDef_3 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → aux_sym_1148 η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ submodule_aux_2 C (submoduleAlgHomDef_6 C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ aux_sym_7125 C (Sum.elim t w) + aux_sym_7125 C (Sum.elim (aux_sym_2662.auxDef_2825 Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ aux_sym_2662.aux_sym_332 C ({t i, t k} : Set F) ≤ 1 ∧
          aux_sym_2662.aux_sym_332 C ({aux_sym_2662.auxDef_2825 Q R i, aux_sym_2662.auxDef_2825 Q R k} : Set F) ≤ 1

instance h_step_4599 : IsDomain aux_sym_10665 := aux_sym_2662.Z.DerivationMvpolyNs40.aux_lem_11662

abbrev aux_sym_10006 : Type := FractionRing aux_sym_10665

def toM {κ : Type} (f : κ → aux_sym_10665) : κ → aux_sym_10006 := fun i => algebraMap aux_sym_10665 aux_sym_10006 (f i)

def aux_sym_8737 (f : aux_sym_10665) : Prop := ∃ c : ℂ, ∀ s : auxDef_1609, (f : auxDef_1609 → ℂ) s = c

def AuxNs2909 {α ι : Type} (z x : α → aux_sym_10665) (w η : ι → aux_sym_10665) : Prop :=
  (∀ i (s : auxDef_1609), 0 < ((z i : auxDef_1609 → ℂ) s).im ∧ (x i : auxDef_1609 → ℂ) s = aux_sym_2662.aux_sym_5590 ((z i : auxDef_1609 → ℂ) s)) ∧
    ∀ j (s : auxDef_1609), (η j : auxDef_1609 → ℂ) s = aux_sym_2662.F.aux_sym_2758 ((w j : auxDef_1609 → ℂ) s)

def complexEventuallyCardDef_3 : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → aux_sym_10665) (w η : ℕ → ι → aux_sym_10665)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, AuxNs2909 (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ aux_sym_8737 (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : auxDef_1609, complexDef_349 N ((x m i : auxDef_1609 → ℂ) s) ((x m k : auxDef_1609 → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, aux_sym_8737 (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ aux_sym_8737 (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        auxDef_10493 ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          auxDef_10493 ℂ (fun m => toM (Sum.elim (x m) (η m)))

def mvpolyComplexDef_11 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), aux_sym_1148 y →
    AlgebraicIndependent aux_sym_4014 (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_4014 (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → aux_sym_10665) (w η : ι → aux_sym_10665), AuxNs2909 z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) aux_sym_4014, (∀ s : auxDef_1609, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : aux_sym_10665) : auxDef_1609 → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : auxDef_1609, ((Sum.elim z w i : aux_sym_10665) : auxDef_1609 → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, aux_sym_8737 (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, aux_sym_8737 (∑ j, b j • w j) ↔ b ∈ submoduleAlgHomDef_6 aux_sym_4014 y

def complexDef_113 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, aux_sym_1148 (η m)) →
    ∀ᶠ m in hyp, finrankSubmoduleDef_9 (submoduleComplexDef_11 (ξ m)) + finrankSubmoduleDef_9 (submoduleAlgHomDef_6 aux_sym_4014 (η m)) + aux_sym_7125 aux_sym_4014 (aux_sym_297 ξ η m) ≤
      finrankSubmoduleDef_9 (submoduleComplexEventuallyDef_2 ξ) + finrankSubmoduleDef_9 (submoduleEventuallyDef aux_sym_4014 η) + auxDef_10493 aux_sym_4014 (aux_sym_297 ξ η)

def auxDef_13029 : Prop := Base → derivationAlgHomCardDef_3
def auxDef_9003 : Prop := Base → derivationAlgHomCardDef_3 → complexEventuallyCardDef_3
def auxDef_8384 : Prop := Base → mvpolyComplexDef_11
def auxDef_5515 : Prop := Base → aux_sym_10678 → AuxNs197 → auxDef_5472 → complexEventuallyCardDef_3 → mvpolyComplexDef_11 → complexDef_113

def aux_sym_1090 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), (∀ a' n', a' + n' < a + n → eventuallyDef_7 a' n') →
    (∀ m, aux_sym_1148 (y m)) → submoduleComplexEventuallyDef_3 (fun m => aux_sym_822 (x m)) = ⊥ → submoduleEventuallyDef_2 y = ⊥ →
    (∀ᶠ m in hyp, aux_sym_7125 ℚ (aux_sym_212 (aux_sym_297 x y)) < finrankSubmoduleDef_9 (submoduleComplexDef_30 (aux_sym_822 (x m))) + finrankSubmoduleDef_9 (aux_sym_2064 (y m))) → auxDef_8310 x y

def AuxNs358 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y →
    (∀ σ : ℕ → aux_decl_973, auxDef_8310 (fun m => aux_sym_4629 (σ m) (x m)) fun m => aux_sym_4629 (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, auxDef_12725 (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, complexDef_637 (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, complexDef_349 N (x m l) (x m l')) ∧
    ∀ aux_sym_3759 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, aux_sym_1422.AuxNs297 N (aux_sym_822 (x m)) l l' → aux_sym_3759 < N

def aux_sym_7414 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), finrankSubmoduleDef_9 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (aux_sym_9569 b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (aux_sym_9569 b (y m))) (g i) * aux_sym_6281 (α i) (y m) = 0

def auxDef_1931 : Prop := Base → aux_sym_10678 → AuxNs197 → aux_sym_1090
def auxDef_11230 : Prop := Base → aux_sym_10678 → AuxNs197 → aux_sym_5246 → AuxNs358
def auxDef_8743 : Prop := Base → aux_sym_10678 → aux_sym_5246 → aux_sym_7414

def AuxNs1888 {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ complexDef_637 (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, complexDef_349 N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ complexDef_637 (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, complexDef_349 N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def auxDef_5336 {a n : ℕ} (x : Fin a → aux_sym_4014) (y : Fin n → aux_sym_4014) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) aux_sym_4014, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < aux_sym_7125 aux_sym_4014 (Sum.elim ξ η) ∧
  finrankSubmoduleDef_9 (submoduleFinsetDef_4 (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ submoduleComplexDef_30 (aux_sym_822 x)) + finrankSubmoduleDef_9 (submoduleAlgHomDef_6 aux_sym_4014 η ⊔ aux_sym_2064 y) ≤
    finrankSubmoduleDef_9 (submoduleComplexDef_11 ξ) + finrankSubmoduleDef_9 (submoduleAlgHomDef_6 aux_sym_4014 η) + aux_sym_7125 aux_sym_4014 (Sum.elim ξ η)

def aux_sym_2246 : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (aux_sym_4881 : Finset (MvPolynomial (aux_sym_2662.AuxNs667.AuxNs3910 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : aux_sym_2662.AuxNs667.AuxNs3910 a n → ℂ)
    (x : Fin a → aux_sym_4014) (y : Fin n → aux_sym_4014), aux_sym_2662.AuxNs667.mvpolyComplexAnalyticDef_2 pp aux_sym_4881 b p → aux_sym_2662.AuxNs667.aux_decl_215 p = Sum.elim (aux_sym_822 x) (aux_sym_822 y) →
    AuxNs1888 pp T (aux_sym_822 x) → (∀ v ∈ aux_sym_2064 y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), aux_sym_1148 η ∧ (∀ G ∈ aux_sym_4881, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        auxDef_5336 x y ξ η

def AuxNs335 : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (aux_sym_4881 : Finset (MvPolynomial (aux_sym_2662.AuxNs667.AuxNs3910 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → aux_sym_4014)
    (y : Fin n → aux_sym_4014), 2 ≤ S → aux_sym_1148 y → aux_sym_92 (Sum.elim x y) ≤ S → aux_decl_254 x + aux_decl_254 y ≤ S →
    (∀ e, ∃ N ≤ S, aux_sym_1422.AuxNs297 N (aux_sym_822 x) (pp e).1 (pp e).2) → (∀ l, aux_sym_6281 (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ aux_sym_4881, MvPolynomial.eval (Sum.elim (aux_sym_822 x) (aux_sym_822 y)) G = 0) →
      ∃ ζ : aux_sym_2662.AuxNs667.AuxNs3910 a n → ℂ, aux_sym_2662.AuxNs667.aux_decl_215 ζ = Sum.elim (aux_sym_822 x) (aux_sym_822 y) ∧
        ∃ d : aux_sym_2662.AuxNs667.auxDef_11160 c c' → ℤ, aux_sym_2662.AuxNs667.mvpolyComplexNormDef_3 pp aux_sym_4881 ((S : ℝ) ^ j) b d ζ

def mvpolyComplexEventuallyDef_13 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∃ (σ : ℕ → aux_decl_973) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, aux_sym_1148 (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (aux_sym_297 x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (aux_sym_297 ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, auxDef_5336 (aux_sym_4629 (σ m) (x m)) (aux_sym_4629 (σ m) (y m)) (ξ m) (η m)

def aux_sym_6164 : Prop :=
  auxDef_1154 → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_116 x y m ≤ (aux_sym_5471 x y m : ℝ) ^ j) → mvpolyComplexEventuallyDef_13 x y

def aux_sym_8862 : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y → mvpolyComplexEventuallyDef_13 x y → False

def auxDef_5932 : Prop := Base → AuxNs197 → AuxNs335
def auxDef_7609 : Prop := Base → aux_sym_10678 → AuxNs197 → auxDef_5472 → complexEventuallyCardDef_3 → aux_sym_2246
def auxDef_7798 : Prop := Base → aux_sym_10678 → AuxNs197 → aux_sym_7669 → AuxNs358 → AuxNs335 → aux_sym_2246 → aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_3 → aux_sym_6164
def auxDef_2627 : Prop := Base → aux_sym_10678 → AuxNs197 → aux_sym_5246 → auxDef_5472 → AuxNs358 → complexDef_113 → aux_sym_8862

def mvpolyComplexEventuallyDef : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → aux_sym_4014) (y : ℕ → ι → aux_sym_4014) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, aux_sym_1148 (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, aux_sym_1148 (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (aux_sym_212 (aux_sym_297 ξ η)) G = 0 ↔ MvPolynomial.aeval (aux_sym_212 (aux_sym_297 x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (aux_sym_6281 b (y m) = 1 → aux_sym_6281 b (η m) = 1) ∧ (b ∈ submoduleAlgHomDef_6 aux_sym_4014 (η m) → aux_decl_372 (aux_sym_6281 b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (complexDef_349 N (x m i) (x m k) ↔ complexDef_349 N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → aux_decl_372 (x m i) ≤ (X m : ℝ) ^ j'

def aux_sym_5882 : Prop :=
  auxDef_1154 → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → aux_decl_973), auxDef_8310 x y → Proj y (aux_sym_5471 x y) A →
    (∀ k m, aux_sym_9569 (A m) (aux_sym_4629 (σ k m) (y m)) = aux_sym_9569 (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        prodDef_71 (aux_sym_5471 x y) (fun k m => aux_sym_4629 (σ k m) (y m)) i r φ j m (aux_sym_4629 (σ i m) (y m)) ∧
        ∀ l, aux_decl_372 (x m l) ≤ (aux_sym_5471 x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, complexDef_349 N (σ k m (x m l') : aux_sym_4014) (σ i m (x m l) : aux_sym_4014)

def aux_sym_3315 : Prop :=
  auxDef_1154 → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) (A : ℕ → Fin n → Fin n → ℤ), auxDef_8310 x y →
    Proj y (aux_sym_5471 x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : aux_decl_973 → Fin (t0 + 1), ∀ σ τ : aux_decl_973,
      aux_sym_9569 (A m) (aux_sym_4629 σ (y m)) = aux_sym_9569 (A m) (y m) → aux_sym_9569 (A m) (aux_sym_4629 τ (y m)) = aux_sym_9569 (A m) (y m) → cl σ = cl τ →
        (∀ l, aux_decl_372 (σ (y m l) / τ (y m l)) ≤ (aux_sym_5471 x y m : ℝ) ^ j) ∧
          ∀ l, aux_decl_372 (x m l) ≤ (aux_sym_5471 x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def auxDef_2723 {a n : ℕ} (x : Fin a → aux_sym_4014) (y u : Fin n → aux_sym_4014) (Y : ℝ) : Set (Fin a ⊕ Fin n → aux_sym_4014) :=
  (fun σ => aux_sym_4629 σ (Sum.elim x y)) ''
    {σ | σ ∈ aux_sym_34 y u Y ∧ ∀ (τ : aux_decl_973) (l : Fin a), aux_decl_372 (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def aux_sym_4799 : Prop :=
  auxDef_1154 → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) (A : ℕ → Fin n → Fin n → ℤ), auxDef_8310 x y →
    Proj y (aux_sym_5471 x y) A → ∃ μ aux_sym_3336 : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (aux_sym_5471 x y m : ℝ) ^ aux_sym_3336 ≤ Y →
      (auxDef_2723 (x m) (y m) (aux_sym_9569 (A m) (y m)) Y).ncard ≤ μ

def auxDef_5351 : Prop := Base → AuxNs197 → auxDef_5472 → mvpolyComplexEventuallyDef
def auxDef_9885 : Prop := Base → aux_sym_10678 → AuxNs197 → aux_sym_5246 → aux_sym_7669 → auxDef_5472 → complexDef_113 → AuxNs358 → mvpolyComplexEventuallyDef → aux_sym_5882
def auxDef_12846 : Prop := Base → AuxNs197 → aux_sym_5882 → aux_sym_3315
def auxDef_737 : Prop := Base → aux_sym_7414 → aux_sym_3315 → aux_sym_4799

def aux_sym_6704 : Prop :=
  ∀ aux_sym_5781 : ℕ, 1024 ≤ aux_sym_5781 → ∃ M : ℕ, ∀ (lam x' : aux_sym_4014) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ complexDef_637 (aux_sym_2662.S.aux_sym_6436 lam : aux_sym_4014) → complexDef_349 N (aux_sym_2662.S.aux_sym_6436 lam : aux_sym_4014) x' → (M : ℝ) < aux_decl_372 lam → M < N →
    ∃ aux_sym_4529 : Finset aux_sym_4014, ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (φ : aux_sym_1797 →+* aux_sym_4014)
      (K : IntermediateField ℚ aux_sym_1797) (l l' : K) (μ : ℕ) (H : Subgroup (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797)),
      (∀ z ∈ aux_sym_4529, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 aux_sym_1797), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ∧ σ (l : aux_sym_1797) ≠ (l : aux_sym_1797)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (aux_decl_372 lam + 1) + 50 * Real.log (6 * N)) / aux_sym_5781 + M)

def aux_sym_2033 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ complexDef_637 (φ (aux_sym_2662.S.aux_sym_6436 l)) → complexDef_349 N (φ (aux_sym_2662.S.aux_sym_6436 l)) (φ l') →
      auxDef_8159 K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (aux_decl_372 l + 1) + 20 * Real.log (2 * N)))

def galoisIntermediateFieldNumberFieldDef_2 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (K : IntermediateField ℚ aux_sym_1797) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 aux_sym_1797),
      (p : 𝓞 aux_sym_1797) ∈ w.asIdeal → Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 aux_sym_1797), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      numberFieldFinrankLogDef_31 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      numberFieldFinrankLogDef_31 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def intermediateFieldNumberFieldFinrankDef_60 {a n : ℕ} (x : Fin a → aux_sym_4014) (y : Fin n → aux_sym_4014) (c : ℕ) (aux_sym_10280 E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* aux_sym_4014) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * aux_sym_92 (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ numberFieldFinrankLogDef_31 K1 ≤ aux_sym_10280 ∧
      numberFieldFinrankLogDef_31 K ≤ E ∧ auxDef_8159 K y' E ∧ ∀ l, aux_decl_372 (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ aux_sym_2662.S.aux_sym_6436 lam = x' l ∧ auxDef_8159 K ![lam, 1 - lam] E

def aux_sym_9809 : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ aux_sym_5781 : ℕ, 1024 ≤ aux_sym_5781 → ∃ M : ℕ, ∀ (aux_sym_4884 aux_sym_6486 h_step_18553 h_step_37845 : ℕ) (x : Fin a → aux_sym_4014)
    (y : Fin n → aux_sym_4014) (A : Fin n → Fin n → ℤ) (Y : ℝ), aux_sym_1148 y → 1 ≤ aux_sym_4884 → 1 ≤ aux_sym_6486 → M ≤ h_step_18553 → (M : ℝ) ≤ Y →
    auxDef_12725 y (aux_sym_4884 ^ (n * n)) → auxDef_12725 (aux_sym_9569 A y) (aux_sym_6486 ^ (n * n)) → (auxDef_2723 x y (aux_sym_9569 A y) Y).ncard ≤ μ →
    (∀ l, aux_decl_372 (x l) ≤ Y ∨ (¬ complexDef_637 (x l) ∧ ∃ l' N, h_step_18553 ≤ N ∧ N ≤ h_step_37845 ∧ complexDef_349 N (x l) (x l'))) →
      intermediateFieldNumberFieldFinrankDef_60 x y c (((aux_sym_92 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + aux_decl_254 (aux_sym_9569 A y) / aux_sym_6486 + h_step_37845 + 1))
        (((aux_sym_92 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + aux_decl_254 (aux_sym_9569 A y) / aux_sym_6486 + h_step_37845 + 1) +
          c * (aux_decl_254 x + aux_decl_254 y) * (1 / aux_sym_4884 + 1 / aux_sym_5781 + (h_step_18553 : ℝ) ^ (-(1 / 6 : ℝ))))

def eventuallyDef_3 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (aux_sym_5471 x y m : ℝ) ^ j < aux_decl_116 x y m

def eventuallyDef_18 {a n : ℕ} (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    intermediateFieldNumberFieldFinrankDef_60 (x m) (y m) c (aux_decl_116 x y m / (aux_sym_5471 x y m : ℝ) ^ j) (ε * aux_decl_116 x y m)

def aux_sym_10280 : Prop :=
  auxDef_1154 → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y → eventuallyDef_3 x y → eventuallyDef_18 x y
def AuxNs119 : Prop :=
  numberFieldFinrankSumDef → ∀ (a n : ℕ) (x : ℕ → Fin a → aux_sym_4014) (y : ℕ → Fin n → aux_sym_4014), auxDef_8310 x y → eventuallyDef_3 x y → eventuallyDef_18 x y → False

def auxDef_3767 : Prop := Base → AuxNs197 → aux_sym_7669 → aux_sym_6704 → aux_sym_2033 → galoisIntermediateFieldNumberFieldDef_2 → aux_sym_9809
def auxDef_9553 : Prop := Base → aux_sym_7669 → AuxNs358 → aux_sym_9809 → aux_sym_4799 → aux_sym_10280
def auxDef_10966 : Prop := Base → aux_sym_7669 → aux_sym_7414 → AuxNs119

theorem aux_lem_22871 (u0 : aux_sym_7338) (m1 : aux_sym_1090) (aux_sym_10146 : aux_sym_6164) (aux_sym_10046 : aux_sym_8862) (e1 : aux_sym_10280) (e2 : AuxNs119) (h : numberFieldFinrankSumDef) (s : ℕ) :
    ∀ a n, a + n = s → eventuallyDef_7 a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : auxDef_8310 x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases aux_sym_4595 : ∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_116 x y m ≤ (aux_sym_5471 x y m : ℝ) ^ j
    · exact aux_sym_10046 a n x y hb (aux_sym_10146 (u0 h) a n x y hb aux_sym_4595)
    · have hl : eventuallyDef_3 x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => aux_sym_4595 ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def eventuallyDef_4 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → aux_sym_4014) (y : ℕ → ι → aux_sym_4014), (∀ m, aux_sym_1148 (y m)) →
    ∀ᶠ m in hyp, finrankSubmoduleDef_9 (submoduleComplexDef_30 (aux_sym_822 (x m))) + finrankSubmoduleDef_9 (aux_sym_2064 (y m)) ≤
      finrankSubmoduleDef_9 (submoduleComplexEventuallyDef_3 fun m => aux_sym_822 (x m)) + finrankSubmoduleDef_9 (submoduleEventuallyDef_2 y) + aux_sym_7125 ℚ (aux_sym_212 (aux_sym_297 x y))

def complexEventuallyCardDef_2 : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, aux_sym_1148 (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankSubmoduleDef_9 (submoduleComplexDef_30 (x m)) + finrankSubmoduleDef_9 (aux_sym_2064 (y m)) + Fintype.card κ ≤
        finrankSubmoduleDef_9 (submoduleComplexEventuallyDef_3 x) + finrankSubmoduleDef_9 (submoduleEventuallyDef_2 y) + aux_sym_7125 ℚ (Sum.elim (aux_sym_212 (aux_sym_297 x y)) (aux_sym_212 T))

def aux_sym_10825 : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ mvpolyIdealComplexDef_50 q,
    (∀ F : MvPolynomial (Fin (a + n)) aux_sym_4014, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ q) →
      aux_sym_1148 (aux_sym_10172 P) ∧ aux_sym_3781 a n q = (a : ℤ) + n - finrankSubmoduleDef_9 (submoduleComplexDef_30 (aux_sym_1780 P)) - finrankSubmoduleDef_9 (aux_sym_2064 (aux_sym_10172 P)) - aux_sym_2662.mvpolyIdealComplexDef_34 q

def aux_sym_3143 : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → aux_sym_3781 a n q < aux_sym_3781 a n p → ∃ F ∈ S, F ∈ q

def auxDef_9990 : Prop := Base → aux_sym_10678 → AuxNs197 → (∀ a n, eventuallyDef_7 a n) → eventuallyDef_4
def auxDef_10233 : Prop := Base → aux_sym_10678 → AuxNs197 → auxDef_5472 → eventuallyDef_4 → complexEventuallyCardDef_2
def auxDef_12135 : Prop := Base → aux_sym_10678 → AuxNs197 → auxDef_5472 → aux_sym_10825
def auxDef_3653 : Prop := Base → aux_sym_10678 → AuxNs197 → auxDef_5472 → aux_sym_10825 → complexEventuallyCardDef_2 → aux_sym_3143
def auxDef_13028 : Prop := (numberFieldFinrankSumDef → aux_sym_3143) → mvpolyIdealComplexDef_31
def auxDef_1629 : Prop := mvpolyIdealComplexDef_31 → auxDef_11480

theorem aux_lem_28438 (b : Base) (n1 : aux_sym_10678) (aux_sym_6544 : AuxNs197) (phi : auxDef_5472) (aux_sym_1186 : auxDef_480) (aux_sym_9071 : auxDef_13700) (u0 : auxDef_5733)
    (aux_sym_5116 : auxDef_13029) (h_step_24915 : auxDef_9003) (aux_sym_8474 : auxDef_8384) (wz : auxDef_5515) (m1 : auxDef_1931) (aux_sym_1112 : auxDef_11230) (aux_sym_9946 : auxDef_8743)
    (c1 : auxDef_5932) (c2 : auxDef_7609) (aux_sym_10146 : auxDef_7798) (aux_sym_10046 : auxDef_2627) (h_step_49627 : aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_3) (aux_sym_7592 : auxDef_5351) (aux_sym_9842 : auxDef_9885)
    (aux_sym_6830 : auxDef_12846) (aux_sym_10713 : auxDef_737) (aux_sym_7167 : aux_sym_6704) (aux_sym_4350 : aux_sym_2033) (aux_sym_7726 : galoisIntermediateFieldNumberFieldDef_2) (aux_sym_8279 : auxDef_3767) (e1 : auxDef_9553) (e2 : auxDef_10966)
    (aux_sym_5270 : auxDef_9990) (aux_sym_5653 : auxDef_10233) (g1 : auxDef_12135) (aux_sym_9003 : auxDef_3653) (aux_sym_10418 : auxDef_13028) (opt : auxDef_1629) : mvpolyIdealComplexDef_31 ∧ auxDef_11480 := by
  have aux_sym_4271 := aux_sym_1186 b
  have aux_sym_9796 := aux_sym_9071 b aux_sym_6544 phi
  have h_step_14457 := h_step_24915 b (aux_sym_5116 b)
  have aux_sym_1113 := wz b n1 aux_sym_6544 phi h_step_14457 (aux_sym_8474 b)
  have hM2 := aux_sym_1112 b n1 aux_sym_6544 aux_sym_4271
  have hM3 := aux_sym_9946 b n1 aux_sym_4271
  have h_step_56185 := aux_sym_10713 b hM3 (aux_sym_6830 b aux_sym_6544 (aux_sym_9842 b n1 aux_sym_6544 aux_sym_4271 aux_sym_9796 phi aux_sym_1113 hM2 (aux_sym_7592 b aux_sym_6544 phi)))
  have hO : numberFieldFinrankSumDef → aux_sym_3143 := fun h => aux_sym_9003 b n1 aux_sym_6544 phi (g1 b n1 aux_sym_6544 phi) (aux_sym_5653 b n1 aux_sym_6544 phi (aux_sym_5270 b n1 aux_sym_6544
    fun a n => aux_lem_22871 (u0 b) (m1 b n1 aux_sym_6544) (aux_sym_10146 b n1 aux_sym_6544 aux_sym_9796 hM2 (c1 b aux_sym_6544) (c2 b n1 aux_sym_6544 phi h_step_14457) h_step_49627)
      (aux_sym_10046 b n1 aux_sym_6544 aux_sym_4271 phi hM2 aux_sym_1113) (e1 b aux_sym_9796 hM2 (aux_sym_8279 b aux_sym_6544 aux_sym_9796 aux_sym_7167 aux_sym_4350 aux_sym_7726) h_step_56185) (e2 b aux_sym_9796 hM3) h _ a n rfl))
  exact ⟨aux_sym_10418 hO, opt (aux_sym_10418 hO)⟩

end

end AuxNs6287
