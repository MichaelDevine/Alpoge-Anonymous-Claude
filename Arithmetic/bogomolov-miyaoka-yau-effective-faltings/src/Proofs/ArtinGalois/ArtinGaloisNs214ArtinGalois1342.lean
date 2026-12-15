import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinearNs2546

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214

open CoreArithmeticNs3662 IntermediateField

def artinGaloisDef_1342 (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] : IntermediateField k Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[k] Ω') (j j' : F →+* F'), MatrixLinearNs2546 i.toRingHom j → MatrixLinearNs2546 e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

def CombinatoricsGraphDegreesNs : Prop :=
  (∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F], 2 ≤ genus Ω F →
    (artinGaloisDef_1342 k Ω F).FG ∧ Algebra.trdeg k (artinGaloisDef_1342 k Ω F) ≤ (3 * genus Ω F - 3 : ℕ)) ∧
  ∀ g ≥ 2, ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra k ℂ] [Algebra k Ω]
    [IsScalarTower k ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g → Algebra.trdeg k (artinGaloisDef_1342 k Ω F) = (3 * g - 3 : ℕ) ∧
      (artinGaloisDef_1342 k Ω F : Set Ω) ⊆ absDef_170 Ω F ∧ Algebra.IsAlgebraic (adjoin ℂ (artinGaloisDef_1342 k Ω F : Set Ω)) Ω

end Arithmetic2.ArtinGaloisNs214
