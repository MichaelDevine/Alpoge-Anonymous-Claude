module

public import Proofs.NumberField.NumberFieldLinearMapAlgHom
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs5906

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem of_alg_hom_complex_lem_8 {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : algHomComplexDerivDef φ m f)
    (hg : algHomComplexDerivDef φ' m' g) : algHomComplexDerivDef (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := aux_sym_10207.AuxNs135.sum_eq_of_complex_finset_lem_6 (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have aux_sym_1264 : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, aux_sym_1264, h, Complex.exp_add, pow_add]
  ring

end

end aux_sym_10207.AuxNs5906
