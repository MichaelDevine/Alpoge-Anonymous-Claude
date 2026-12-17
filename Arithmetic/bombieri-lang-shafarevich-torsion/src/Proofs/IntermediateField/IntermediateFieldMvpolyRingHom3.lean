import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom13
import Proofs.IntermediateField.IntermediateFieldAlgHom5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField Set
open aux_sym_4033.aux_sym_7037 (auxDef_11332 aux_sym_9507 aux_sym_7783)
open aux_sym_9017 (auxDef_8165)
open aux_sym_10583 (aux_sym_407)
open aux_sym_4970.AuxStruct245
section aux_sym_4681
variable {L : Type} {N s r : ℕ}
def aux_sym_139 (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def complexOptionEvalDef (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ aux_sym_10496 m (aux_sym_139 C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, aux_sym_2554 n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, aux_sym_5800 n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, aux_sym_9507 n y (a l)) ∧ ∀ o, auxDef_11332 n (Sum.elim a (η i)) (η j o) ∧ auxDef_11332 n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, aux_sym_2554 n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end aux_sym_4681
def auxDef_7314 (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := aux_sym_7783 fun σ C => σ ≤ C ∧ auxDef_8165 fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), aux_sym_9017.AuxStruct27.AuxNs200 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → AuxNs345 σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def mvpolyAlgHomAevalDef_40 : Prop := auxDef_7314 fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def intermediateFieldAlgHomDef_22 : Prop := auxDef_7314 fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, aux_sym_9090 m κ ξ j η f
def auxDef_13107 (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => complexOptionEvalDef n m C e ξ η f
def auxDef_12170 : Prop := auxDef_13107 fun _ O => ∃ n, O n
def auxDef_4959 : Prop := aux_sym_7783 fun σ c => auxDef_13107 fun s O => s ≤ σ → ∃ n ≤ c, O n
def auxDef_12340 : Prop := auxDef_12170 → auxDef_4959
def intermediateFieldOptionDef (h : ∀ (L : Type) [Field L], Prop) : Prop := aux_sym_7783 fun σ c => auxDef_8165 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, aux_sym_9090 m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ aux_sym_407 k (η i) ≠ aux_sym_407 k (η j))
def ringHomComplexDef_42 : Prop := auxDef_4959 → intermediateFieldOptionDef fun L _ => Nonempty (L →+* ℂ)
def ringHomComplexDef_49 : Prop := (intermediateFieldOptionDef fun L _ => Nonempty (L →+* ℂ)) → intermediateFieldOptionDef fun _ _ => True
def auxDef_4677 : Prop := intermediateFieldAlgHomDef_22 → (intermediateFieldOptionDef fun _ _ => True) → auxDef_13971 ∧ AuxNs8
theorem aux_lem_13482 (aux_sym_572 : intermediateFieldAlgHomDef_22) (c : auxDef_12170) (s : auxDef_12340) (n : ringHomComplexDef_42) (d : ringHomComplexDef_49) (t : auxDef_4677) : auxDef_13971 ∧ AuxNs8 := t aux_sym_572 (d (n (s c)))
end AuxNs2186
