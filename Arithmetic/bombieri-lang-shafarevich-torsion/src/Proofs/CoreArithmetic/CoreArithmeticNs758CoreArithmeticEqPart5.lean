module
public import Proofs.PolynomialRings.CoreArithmeticNs758InjStruct24

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct

theorem core_arithmetic_eq_lem_14400 : IsPolynomialRingsEqPred1038 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] artin_galois_eq_lem_7100 B y c ≃ₐ[B] L ⊗[A] artin_galois_eq_lem_7100 A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have h_eq_hyp_4880 : f.symm ⟨_, submodule_abs_mem_lem_46 y a c⟩ = (1 : B) ⊗ₜ ⟨_, submodule_abs_mem_lem_46 y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, submodule_abs_mem_lem_46 y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, submodule_abs_mem_lem_46 y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, h_eq_hyp_4880]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : artin_galois_eq_lem_7100 A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
