import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 Set
def ringHomAlgHomDef_62 : Prop := AuxNs6835 fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), AuxNs15 k L →
  IsTranscendenceBasis k t → aux_sym_2744 k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  auxDef_13048 (adjoin k (range s)) S → auxDef_13048 Ω L
def auxDef_10771 : Prop := ringHomAlgHomProdDef → auxDef_6731 → AuxNs5791 → auxDef_13956 → ringHomAlgHomDef_62
def auxDef_2205 : Prop := auxDef_6731 → ringHomAlgHomDef_62 → intermediateFieldRingHomAlgHomDef_2
def auxDef_8165 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def algHomDef_39 : Prop := auxDef_8165 fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ aux_sym_407 k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (aux_sym_444 : ν → L'), s ∉ aux_sym_407 k c' → aux_sym_407 k (Sum.elim c ξ) ≤ aux_sym_407 k (Sum.elim (algebraMap _ L' ∘ c') aux_sym_444) →
    (∀ x : ν → k, aux_sym_407 k (Sum.elim c ξ) ≤ aux_sym_407 k (Sum.elim c' x) → aux_sym_407 k aux_sym_444 ≤ aux_sym_407 k x) → auxDef_13048 k (adjoin k (range (aux_sym_444 ∘ e))) →
    auxDef_13048 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def intermediateFieldSubmoduleDef_2 : Prop := AuxNs6835 fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → aux_sym_7939 ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ aux_sym_407 F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ aux_sym_407 F ξ ≤ aux_sym_407 F x ∧ P ∉ aux_sym_407 F x) → ∀ W : IntermediateField F L, auxDef_13048 F W → W = ⊥
def auxDef_8904 : Prop := auxDef_6731 → intermediateFieldSubmoduleDef_2 → algHomDef_39 → AuxStruct27.auxDef_122
def iUnionDef_3 : Prop := auxDef_8165 fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ AuxStruct27.AuxNs200 B Z
def auxDef_9894 : Prop := iUnionDef_3 → AuxStruct27.auxDef_122 → AuxStruct27.aux_sym_280
def auxDef_8984 : Prop := AuxStruct27.aux_sym_280 → AuxStruct27.AuxNs20
def auxDef_2283 : Prop := (AuxStruct27.auxDef_122 → auxDef_122) ∧ (AuxStruct27.aux_sym_280 → aux_sym_280) ∧ (AuxStruct27.AuxNs20 → AuxNs20)
def auxDef_12925 : Prop := auxDef_12162 → auxDef_6731 → AuxNs5791 → auxDef_5391 → auxDef_11663 → cardDef_131 → algHomDef_39 → iUnionDef_3 → AuxStruct27.AuxNs125
theorem aux_lem_2435 (g : intermediateFieldAlgHomDef_16 ∧ auxDef_6544) (aux_sym_1466 : ringHomAlgHomProdDef) (sub : auxDef_6731) (aux_sym_9054 : AuxNs5791) (l : auxDef_13956) (aux_sym_3262 : auxDef_10771) (aux_sym_493 : auxDef_2205) (aux_sym_425 : ringHomAlgHomDef_62 → algHomDef_39) (aux_sym_6331 : intermediateFieldSubmoduleDef_2) (aux_sym_3670 : auxDef_8904)
    (comp : iUnionDef_3) (aux_sym_5928 : auxDef_9894) (aux_sym_4293 : auxDef_8984) (q : auxDef_2283) (hyp : auxDef_313) (aux_sym_6388 : GT.auxDef_56) : AuxNs305 ∧ AuxStruct27.AuxNs305 :=
  have k := aux_sym_3262 aux_sym_1466 sub aux_sym_9054 l
  have u := aux_sym_3670 sub aux_sym_6331 (aux_sym_425 k)
  have c := aux_sym_5928 comp u
  ⟨⟨⟨g.1, g.2, aux_sym_493 sub k⟩, q.1 u, q.2.1 c, q.2.2 (aux_sym_4293 c), hyp aux_sym_6388 sub (q.2.2 (aux_sym_4293 c))⟩, u, c, aux_sym_4293 c⟩
end aux_sym_9017
