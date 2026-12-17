module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open AuxNs5957

private lemma aux_lem_4552 (ext : intermediateFieldDerivationDef_13) : intermediateFieldDerivationSumDef_2 := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma aux_lem_23264 (ext : intermediateFieldDerivationDef_13) : intermediateFieldDerivationRingHomDef_3 := by
  intro K₀ K _ _ _ _ j aux_sym_6518 κ s T₀ D₀ D hT hj h_step_19176 hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ aux_sym_6518 K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), h_step_19176.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, h_step_19176.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem aux_lem_29811 : auxDef_2962 := fun ext => ⟨aux_lem_4552 ext, aux_lem_23264 ext⟩

end aux_sym_5167.V.aux_sym_6479.AuxNs370
