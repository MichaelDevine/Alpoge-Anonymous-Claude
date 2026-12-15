module
public import Proofs.PolynomialRings.CoreArithmeticNs758InjStruct24
public import Mathlib.RingTheory.Etale.Kaehler

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open KaehlerDifferential

theorem schemes_curves_eq_lem_2300 : IsPolynomialRingsEqPred950 := by
  intro A B σ _ _ _ _ _ M _ f W F
  have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization M
  have hB := isBaseChange_of_formallyEtale ℤ A B
  let form : σ → Ω[B⁄ℤ] →ₗ[B] B := fun i =>
    hB.lift ((Algebra.linearMap A B).comp (F.part i).liftKaehlerDifferential)
  have h_step_hyp_27532 (i : σ) (a : A) :
      form i (D ℤ B (algebraMap A B a)) = algebraMap A B (F.part i a) := by
    rw [← map_D ℤ ℤ A B]
    exact (hB.lift_eq _ _).trans (by simp)
  have prop_fld_942 (i : σ) (b : B) : (form i).compDer (D ℤ B) b = form i (D ℤ B b) := rfl
  refine ⟨⟨fun i => (form i).compDer (D ℤ B), fun i j => ?_, fun b => ?_⟩⟩
  · rw [prop_fld_942, h_step_hyp_27532, F.prop_fld_942]
    split_ifs <;> simp
  · have key : (algebraMap A B W • LinearMap.id : Ω[B⁄ℤ] →ₗ[B] Ω[B⁄ℤ]) =
        ∑ i, (LinearMap.toSpanSingleton B _ (D ℤ B (algebraMap A B (f i)))).comp (form i) := by
      refine LinearMap.ext_on_range (span_range_map_derivation_of_isLocalization ℤ A B M)
        fun a => ?_
      simp only [Function.comp_apply, map_D, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, h_step_hyp_27532]
      simpa [algebraMap_smul] using congr_arg (map ℤ ℤ A B) (F.expand a)
    simpa [prop_fld_942] using LinearMap.congr_fun key (D ℤ B b)

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
