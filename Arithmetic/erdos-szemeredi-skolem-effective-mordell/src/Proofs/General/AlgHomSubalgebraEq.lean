module

public import Proofs.MvPolynomial.MvpolyLinearMapIdeal

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem aux_eq_lem_7459 (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, aux_mem_lem_2352 y a o⟩ : aux_sym_7565 B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (aux_sym_7565 B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem aux_eq_lem_11353 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    auxDef_4159 B T hy o o = 1 := by
  have h : auxDef_6989 B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [auxDef_4159, h]

private theorem alg_hom_lem_96 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y o)).range =
      subalgebraDef_21 T (auxDef_4159 B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (aux_eq_lem_7459 y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, subalgebraDef_21, aux_eq_lem_11353, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem aux_lem_8822 : auxDef_2388 := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : aux_sym_7565 B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (aux_sym_7565 B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (alg_hom_lem_96 T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
