import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

open IntermediateField

private theorem aux_eq_lem_24 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def derivationRingHomAlgHomDef_17 {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem aux_lem_25452 : auxDef_12159 := by
  intro h_step_23429 hAlg h_step_19766 k F _ _ _ hC x hx
  obtain ⟨aux_sym_6778, hfin⟩ := h_step_23429 k F x hx
  have := hC.fld_2218
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have h_step_2570 : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp aux_sym_6778
  obtain ⟨A₀, h_step_32218, h_step_6377⟩ := h_step_19766 k (adjoin k {x}) (AdjoinSimple.gen k x) h_step_2570
    (aux_eq_lem_24 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have h_step_5159 : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [h_step_32218, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨derivationRingHomAlgHomDef_17 A h_step_5159, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [h_step_6377, map_one] at h
  exact h

end aux_sym_5167.AuxNs6291
