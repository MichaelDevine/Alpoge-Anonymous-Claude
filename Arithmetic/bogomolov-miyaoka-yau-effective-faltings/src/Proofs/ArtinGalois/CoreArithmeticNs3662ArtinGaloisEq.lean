import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

open IntermediateField

private theorem artin_galois_eq_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def artinGaloisDef_1382 {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem artin_galois_eq_lem_7998 : IsArtinGaloisEqPred1916 := by
  intro h_ne_zero_hyp_828 hAlg h_le_hyp_5486 k F _ _ _ hC x hx
  obtain ⟨matrix_linear_mem_lem_1702, hfin⟩ := h_ne_zero_hyp_828 k F x hx
  have := hC.val_fld_5046
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have h_step_hyp_2966 : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp matrix_linear_mem_lem_1702
  obtain ⟨A₀, h_step_hyp_36510, h_step_hyp_7266⟩ := h_le_hyp_5486 k (adjoin k {x}) (AdjoinSimple.gen k x) h_step_hyp_2966
    (artin_galois_eq_lem_6 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have h_step_hyp_5882 : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [h_step_hyp_36510, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨artinGaloisDef_1382 A h_step_hyp_5882, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [h_step_hyp_7266, map_one] at h
  exact h

end Arithmetic2.CoreArithmeticNs3662
