import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open MvPolynomial

def aux_sym_6058 (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure AuxStruct114 (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def aux_sym_8270 (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def aux_sym_17 (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def aux_sym_1701 {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def AuxNs30 {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, aux_sym_1701 R (P.coeff m)

class AuxNs165 (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] AuxNs165.fin
instance (K : Type) : AuxNs165 K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : AuxNs165 ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : AuxNs165 K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : AuxNs165 K α] [b : AuxNs165 K β] : AuxNs165 K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : AuxNs165 K α] : AuxNs165 K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [AuxNs165 K α] : AuxNs165 K (Matrix σ τ α) := inferInstanceAs (AuxNs165 K (σ → τ → α))
def aux_decl_368 (K α : Type) [AuxNs165 K α] : ℕ := Fintype.card (AuxNs165.ι K α)

structure aux_sym_4578 (K : Type) where
  W : Type
  r : W → K → K → Prop
def auxDef_12410 : aux_sym_4578 ℂ := ⟨Unit, fun _ x y => x = y⟩
def auxDef_4665 : aux_sym_4578 ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def complexDef_579 : aux_sym_4578 ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : aux_sym_4578 K) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (AuxNs165.ι K α) K) : K := eval (AuxNs165.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, AuxNs30 R P → AuxNs30 R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def auxDef_1846 (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def aux_sym_7951 (f : α → β) : Prop := ∀ j, ∃ P, AuxNs30 R P ∧ ∀ a, AuxNs165.e (K := K) (f a) j = ev a P
def auxDef_6426 (b : β) : Prop := ∀ j, aux_sym_1701 R (AuxNs165.e (K := K) b j)
def aux_sym_9152 (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (AuxNs165.ι K (α × K)) K, AuxNs30 R P ∧
  ev (a, AuxNs165.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev aux_sym_7604 {α : Type} [AuxNs165 ℂ α] (R : ℕ) (S : α → Prop) : Prop := auxDef_1846 auxDef_12410 R fun _ => S
abbrev aux_sym_6662 {α : Type} [AuxNs165 ℝ α] (R : ℕ) (S : α → Prop) : Prop := auxDef_1846 auxDef_4665 R fun _ => S
abbrev aux_sym_5796 {α : Type} [AuxNs165 ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := auxDef_1846 complexDef_579 R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def aux_sym_4240 {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end aux_sym_4729
