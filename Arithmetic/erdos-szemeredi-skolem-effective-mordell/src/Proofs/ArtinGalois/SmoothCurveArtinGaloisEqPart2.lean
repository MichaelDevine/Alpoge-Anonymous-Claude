import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

theorem artin_galois_eq_lem_2990 : IsCoreArithmeticEqPred2500 := by
  intro _ h_step_hyp_9082 h_step_hyp_31798 h_ne_zero_hyp_1314 h_step_hyp_56208 M Γ Γ'
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := h_ne_zero_hyp_1314 M Γ t ht
  obtain ⟨Z'⟩ := h_ne_zero_hyp_1314 M Γ' t ht
  have h1 := (h_step_hyp_56208 M Γ t Z ht).1
  have h2 := (h_step_hyp_56208 M Γ' t Z' ht).1
  let h_eq_hyp_9702 : (Z.S ⊕ Z'.S) → CoreArithmeticNs1128 M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let CoreArithmeticNs2378 : ∀ i, ValuationSubring (h_eq_hyp_9702 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (h_eq_hyp_9702 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let matrix_linear_eq_zero_of_norm_lem_2 : ∀ i, (h_eq_hyp_9702 i).V := fun i =>
    Sum.rec (motive := fun i => (h_eq_hyp_9702 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have h_step_hyp_46676 : ∀ i, MatrixLinearStruct96 (h_eq_hyp_9702 i) (CoreArithmeticNs2378 i) (Af i) ∧ MvpolyPolyStruct58 t (Af i) (matrix_linear_eq_zero_of_norm_lem_2 i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((h_step_hyp_9082 M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) coeff_ne_zero_of_val_lem
    · exact absurd ((h_step_hyp_9082 M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm coeff_ne_zero_of_val_lem
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := h_step_hyp_31798 M (Z.S ⊕ Z'.S) h_eq_hyp_9702 CoreArithmeticNs2378 Af t (fun i => (h_step_hyp_46676 i).1) hinj ht matrix_linear_eq_zero_of_norm_lem_2
    (fun i => (h_step_hyp_46676 i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, finrankDef_16 M.PolynomialRingsStruct14 (CoreArithmeticNs2378 (Sum.inl q)) ((h_eq_hyp_9702 (Sum.inl q)).ρ (matrix_linear_eq_zero_of_norm_lem_2 (Sum.inl q))))
      = ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, finrankDef_16 M.PolynomialRingsStruct14 (CoreArithmeticNs2378 (Sum.inr q)) ((h_eq_hyp_9702 (Sum.inr q)).ρ (matrix_linear_eq_zero_of_norm_lem_2 (Sum.inr q))))
      = ∑ Q ∈ Z'.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => finrankDef_16 M.PolynomialRingsStruct14 Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end Arithmetic2.SmoothCurve
