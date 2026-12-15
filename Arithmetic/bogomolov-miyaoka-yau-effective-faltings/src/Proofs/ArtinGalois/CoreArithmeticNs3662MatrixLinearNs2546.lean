import Proofs.ArtinGalois.CoreArithmeticNs3662ExtMatrixLinearNs232

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField

structure MatrixLinearNs2546 {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (i : k →+* k') (j : F →+* F') : Prop where
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  gen : adjoin k' (Set.range j) = ⊤
  free : ∃ x, Transcendental k' (j x)

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def absDef_170 : IntermediateField ℂ Ω where
  carrier := {μ | ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), MatrixLinearNs2546 i.toRingHom j → MatrixLinearNs2546 e.toRingHom j' → i μ = e μ}
  mul_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_mul, map_mul, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  add_mem' ha hb Ω' F' _ _ _ _ _ i e j j' h h' := by
    rw [map_add, map_add, ha Ω' F' i e j j' h h', hb Ω' F' i e j j' h h']
  algebraMap_mem' c Ω' F' _ _ _ _ _ i e j j' _ _ := by rw [i.commutes, e.commutes]
  inv_mem' a ha Ω' F' _ _ _ _ _ i e j j' h h' := by rw [map_inv₀, map_inv₀, ha Ω' F' i e j j' h h']

structure ArtinGaloisNs1996 (g : ℕ) : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 Ω F
  finrank_mem_lem_8 : genus Ω F = g
  dim : Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ)
  alg : Algebra.IsAlgebraic (absDef_170 Ω F) Ω

def IsArtinGaloisExistsPred244 : Prop :=
  ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F), ArtinGaloisNs1996 Ω F g

def ArtinGaloisStruct64 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F],
  2 ≤ genus Ω F → (absDef_170 Ω F).FG ∧ Algebra.trdeg ℂ (absDef_170 Ω F) ≤ (3 * genus Ω F - 3 : ℕ)

end Arithmetic2.CoreArithmeticNs3662
