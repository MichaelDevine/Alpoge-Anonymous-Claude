import Proofs.Valuation.ValuationDerivationFinset
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)

def AuxNs1828 (t : F) : Prop := auxDef_7003 S.aux_sym_6643 t ∧ ∀ g, S.aux_sym_6643 (D g * t) ≤ S.aux_sym_6643 g * S.aux_sym_6643 (D t)
def auxDef_7427 (X : Set S.Dir) : Prop := ∃ t, AuxNs1828 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t) →
  ∀ d, aux_sym_9748 (S.w d g) - 1 ≤ aux_sym_9748 (S.w d (D g)) ∧ (0 ≤ aux_sym_9748 (S.w d g) → 0 ≤ aux_sym_9748 (S.w d (D g))) ∧
    (d ∈ X → aux_sym_9748 (S.w d g) ≤ aux_sym_9748 (S.w d (D g)))
def subalgebraDef_14 (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ aux_sym_9748 (S.w d g)
def valuationDef_23 (q : F → F) (aux_sym_10853 : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, aux_sym_9762 K v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ aux_sym_10853, aux_sym_9748 (S.w d g) = aux_sym_9748 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure AuxNs2334 (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → aux_sym_348 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, AuxStruct248 ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ subalgebraDef_14 (S x) (q x d) base d ∨
    valuationDef_23 (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), aux_sym_9748 ((S e'.1).w e'.2 g) = -aux_sym_9748 ((S e.1).w e.2 g) ∧
      aux_sym_6360 ((S e'.1).w e'.2 g) = aux_sym_6360 ((S e.1).w e.2 g) - len * aux_sym_9748 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  aux_sym_3986 : ∀ x, Set (S x).Dir
  height : V → ℕ
  fld_2792 : ∀ x, auxDef_7427 (S x) (aux_sym_3986 x)
  side : ∀ e e', Edge e e' → e.2 ∈ aux_sym_3986 e.1 ∨ (aux_sym_3986 e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, aux_sym_9762 K v → (∃ g ∈ base, aux_sym_9748 (v g) ≠ 0) →
    ∃ x d, AuxNs3697 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def auxDef_7250 : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (AuxNs2334 D base T)

def auxDef_9509 : Prop := aux_sym_57 fun p _ _ _ _ D => p = 2 → aux_decl_37 D ∧ auxDef_7250 D

end aux_sym_5167.aux_sym_6426
