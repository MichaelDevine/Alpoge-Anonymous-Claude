import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs886

theorem artin_galois_eq_of_scheme_lem (hS : Scheme.SchemesCurvesStruct36) (E K : Type) [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462]
    [Field K] [Algebra ArtinGaloisStruct462 K] (C : SmoothCurve E) (j : C.field →+* K) (hj : CoreArithmeticNs2200 C j)
    (σ : ArtinGaloisStruct462 →+* ℂ) :
    ∃ e : SmoothCurve.AbelianHeightsNs2 K σ ≃ SmoothCurve.AbelianHeightsNs2 C.field (σ.comp (algebraMap E ArtinGaloisStruct462)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap ArtinGaloisStruct462 K).comp (algebraMap E ArtinGaloisStruct462)).toAlgebra
  have _ : IsScalarTower E ArtinGaloisStruct462 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have h_eq_hyp_9734 : SmoothCurve.IsFunctionField E C.field := (hS.IsCombinatoricsGraphIffPred16 E C).1
  obtain ⟨h_step_hyp_31246, -, -⟩ := hS.val_fld_90 E C.field ArtinGaloisStruct462 K h_eq_hyp_9734 inferInstance hj.2
  have _ := h_step_hyp_31246
  let _ : Algebra E ℂ := (σ.comp (algebraMap E ArtinGaloisStruct462)).toAlgebra
  have back : ∀ ψ : SmoothCurve.AbelianHeightsNs2 C.field (σ.comp (algebraMap E ArtinGaloisStruct462)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap ArtinGaloisStruct462 K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : ArtinGaloisStruct462 →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap ArtinGaloisStruct462 K) = χ₂.comp (algebraMap ArtinGaloisStruct462 K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : ArtinGaloisStruct462 →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E ArtinGaloisStruct462 a)
    rw [hj.1 a]
    exact congrArg (fun g : ArtinGaloisStruct462 →+* ℂ => g (algebraMap E ArtinGaloisStruct462 a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end ArtinGaloisNs886

theorem ArtinGaloisNs886 : IsSchemeEqPred6 := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := ArtinGaloisNs886.artin_galois_eq_of_scheme_lem hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : SmoothCurve.AbelianHeightsNs2 K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : SmoothCurve.AbelianHeightsNs2 C.field (σ.comp (algebraMap E ArtinGaloisStruct462)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [SmoothCurve.IsNormSumIntegralEqPred]
  exact MeasureTheory.lintegral_congr fun T => key T

end Arithmetic2.Parshin.WittSubspaceLawsNs2
