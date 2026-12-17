module
public import Proofs.Measure.MeasureMvpolyFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct

theorem aux_lem_18660 : auxDef_8947 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] aux_sym_7565 B y c ≃ₐ[B] L ⊗[A] aux_sym_7565 A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have h_step_28292 : f.symm ⟨_, aux_mem_lem_2352 y a c⟩ = (1 : B) ⊗ₜ ⟨_, aux_mem_lem_2352 y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, aux_mem_lem_2352 y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, aux_mem_lem_2352 y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, h_step_28292]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : aux_sym_7565 A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end aux_sym_5167.aux_sym_6953.AuxNs1443
