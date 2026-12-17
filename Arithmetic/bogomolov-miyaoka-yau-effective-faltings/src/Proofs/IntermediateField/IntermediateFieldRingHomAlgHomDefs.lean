import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField

structure AuxNs5990 {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def aux_sym_3255 : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), AuxNs5990 i.toRingHom j → AuxNs5990 e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure AuxNs4317 (g : ℕ) : Prop where
  aux_sym_5632 : AuxNs699 Ω F
  aux_sym_9579 : aux_sym_2928 Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (aux_sym_3255 Ω F) Ω

def complexDef_291 : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), AuxNs4317 Ω F g

def complexDef_70 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F],
  2 ≤ aux_sym_2928 Ω F → (aux_sym_3255 Ω F).FG ∧ Algebra.trdeg ℂ (aux_sym_3255 Ω F) ≤ (3 * aux_sym_2928 Ω F - 3 : ℕ)

end aux_sym_5167.AuxNs6291
