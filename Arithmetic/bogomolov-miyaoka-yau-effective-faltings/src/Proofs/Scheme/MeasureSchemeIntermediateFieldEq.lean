import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs2118

theorem alg_hom_eq_of_ring_hom_complex_lem_6 (hS : Scheme.AuxStruct70) (E K : Type) [Field E] [NumberField E] [Algebra E aux_sym_7787]
    [Field K] [Algebra aux_sym_7787 K] (C : AuxNs2369 E) (j : C.field →+* K) (hj : aux_sym_5838 C j)
    (σ : aux_sym_7787 →+* ℂ) :
    ∃ e : AuxNs2369.AuxNs43 K σ ≃ AuxNs2369.AuxNs43 C.field (σ.comp (algebraMap E aux_sym_7787)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap aux_sym_7787 K).comp (algebraMap E aux_sym_7787)).toAlgebra
  have _ : IsScalarTower E aux_sym_7787 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have h_step_55675 : AuxNs2369.auxDef_3164 E C.field := (hS.aux_sym_4681 E C).1
  obtain ⟨h_step_27571, -, -⟩ := hS.fld_39 E C.field aux_sym_7787 K h_step_55675 inferInstance hj.2
  have _ := h_step_27571
  let _ : Algebra E ℂ := (σ.comp (algebraMap E aux_sym_7787)).toAlgebra
  have back : ∀ ψ : AuxNs2369.AuxNs43 C.field (σ.comp (algebraMap E aux_sym_7787)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap aux_sym_7787 K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : aux_sym_7787 →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap aux_sym_7787 K) = χ₂.comp (algebraMap aux_sym_7787 K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin aux_sym_7787 (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : aux_sym_7787 →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E aux_sym_7787 a)
    rw [hj.1 a]
    exact congrArg (fun g : aux_sym_7787 →+* ℂ => g (algebraMap E aux_sym_7787 a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end AuxNs2118

theorem AuxNs2118 : schemeDef_88 := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := AuxNs2118.alg_hom_eq_of_ring_hom_complex_lem_6 hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : AuxNs2369.AuxNs43 C.field (σ.comp (algebraMap E aux_sym_7787)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [AuxNs2369.integralRingHomComplexDef]
  exact MeasureTheory.lintegral_congr fun T => key T

end aux_sym_5167.AuxNs6225.aux_sym_3661
