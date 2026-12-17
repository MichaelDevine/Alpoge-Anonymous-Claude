import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomDefs

noncomputable section

namespace aux_sym_5167.AuxNs727

open AuxNs6291 IntermediateField

def intermediateFieldRingHomAlgHomDef_9 (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), AuxNs5990 i.toRingHom j → AuxNs5990 e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def AuxNs291 : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [AuxNs699 Ω F], 2 ≤ aux_sym_2928 Ω F →
    (intermediateFieldRingHomAlgHomDef_9 k Ω F).FG ∧ Algebra.trdeg k (intermediateFieldRingHomAlgHomDef_9 k Ω F) ≤ (3 * aux_sym_2928 Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g → Algebra.trdeg k (intermediateFieldRingHomAlgHomDef_9 k Ω F) = (3 * g - 3 : ℕ) ∧
      (intermediateFieldRingHomAlgHomDef_9 k Ω F : Set Ω) ⊆ aux_sym_3255 Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (intermediateFieldRingHomAlgHomDef_9 k Ω F : Set Ω)) Ω

end aux_sym_5167.AuxNs727
