import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7
import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197
open MvPolynomial IntermediateField AuxNs aux_sym_9017 GT Set

section aux_sym_4681
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def aux_sym_2928 : ℕ :=
  sInf {g | ∀ D : aux_sym_9762 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)}
variable {E}
def aux_sym_3628 (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def aux_sym_10349 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def aux_decl_297 (J : Set ι) (y : ι → E) : ℕ := {v : aux_sym_9762 k E | ¬ aux_sym_10349 J v.val y}.ncard
def AuxNs985 (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def AuxNs376 (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (aux_sym_10349 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def derivationDef_12 (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  AuxNs985 z D ∧ 0 < m ∧ g ≠ 0 ∧ AuxNs376 D J x m ![1] g ∧ ∀ i, AuxNs376 D J x m ![1] (g * z i)
variable (R) in
def AuxNs6255 [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [AuxNs699 k E] (p : R → E), aux_sym_3628 k G p → q C E p
end aux_sym_4681

def AuxNs1888 (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def aux_sym_5681 : Prop := AuxNs1888 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), AuxNs985 z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, AuxNs376 D J x m a (f i)) → ∀ ε > (0 : ℝ),
    AuxNs6255 k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * aux_decl_297 k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (aux_sym_2928 k E + ∑ i, aux_sym_377 k (p (b i))) : ℕ)
def auxDef_8874 : Prop := AuxNs1888 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => derivationDef_12 Ω J x →
  AuxNs6255 k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * aux_sym_2928 k E + aux_decl_297 k J (p ∘ x) - 2 + ∑ i, aux_sym_377 k (p (b i))) : ℕ)
def AuxNs5459 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → auxDef_13048 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [AuxNs699 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, aux_sym_377 k (y i) ≤ B * (aux_sym_2928 k E - 1)
def auxDef_218 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [AuxNs699 k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : aux_sym_9762 k E | d * v.aux_decl_853 y < v.aux_sym_61 (aeval y F)}.ncard + C * aux_sym_2928 k E

def auxDef_8873 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → auxDef_13048 Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, aux_sym_3628 Ω G p) → ∃ K : IntermediateField k R, auxDef_13048 k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, aux_sym_3628 Ω G p → p a ∈ range (algebraMap k Ω)
def auxDef_56 : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [AuxNs699 k E], aux_sym_4076 k E = 2 - 2 * aux_sym_2928 k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), derivationDef_12 Ω univ x ↔ auxDef_13048 Ω R

def AuxNs305 : Prop := aux_sym_5681 ∧ auxDef_8874 ∧ AuxNs5459 ∧ auxDef_218 ∧ auxDef_8873 ∧ auxDef_56

end aux_sym_3197
