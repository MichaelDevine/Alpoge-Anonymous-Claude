import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule13
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22

set_option autoImplicit false
noncomputable section
namespace AuxNs2028
open IntermediateField GT aux_sym_10583 Submodule Set Filter aux_sym_9017 Classical Pointwise
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22)
open AuxNs5946 (aux_sym_7787)
def cardDef_78 : Prop := auxDef_4654 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, SubmoduleCardStruct Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → AuxNs5705 p y C (aux_sym_5458 Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (aux_sym_5458 Ω (D <| .inr ·) x θ a 1)
def auxDef_4329 : Prop := auxDef_4654 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, AuxNs5705 p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', AuxNs720 p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def auxDef_11159 : Prop := auxDef_11956 → auxDef_13684 → auxDef_8569 → finsetCardDef_64 → cardDef_78 → auxDef_4329 → finsetDef_263
def auxDef_2040 : Prop := auxDef_4654 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → AuxNs423 (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, AuxNs3403 p y C (W ^ (J - i) * K i) F
def submoduleEventuallyFinsetDef : Prop := auxDef_11751 aux_sym_7787 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, aux_sym_7418 Ω y D s w a b V → ∀ W : aux_sym_7879 aux_sym_7787, aux_sym_22 W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in aux_sym_8188, p % m = 1 → ∃ h ∈ F p, aux_sym_4713 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, aux_sym_4713 (W R p) g = aux_sym_4713 _ h * aux_sym_4713 _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], auxDef_3532 aux_sym_7787 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule aux_sym_7787 L, M.FG ∧
    (∀ g ∈ M, aux_sym_3717 aux_sym_7787 t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in aux_sym_8188, p % m = 1 → ∀ [aux_sym_9773 (W Ω p) (W L p)] (T : Submodule (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = aux_sym_4713 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ aux_sym_4713 (W L p) '' M}
def auxDef_11431 : Prop := auxDef_13684 → auxDef_12252 → derivationSubmoduleAlgHomDef_2 → auxDef_2040 → submoduleEventuallyFinsetDef
def auxDef_13707 : Prop := submoduleEventuallyFinsetDef → linIndepFinsetDef_2
end AuxNs2028
