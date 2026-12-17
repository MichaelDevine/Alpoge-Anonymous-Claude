module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEqZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual

open MvPolynomial Filter AuxNs4317

namespace AuxNs2959

theorem aeval_lem_22 {σ A : Type} [CommRing A] [Algebra aux_sym_7787 A] {P : MvPolynomial σ aux_sym_7787} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end AuxNs2959

open AuxNs2959 in
public theorem aux_lem_4593 : auxDef_3967 := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (complex_eventually_of_matrix_lem (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : AuxNs4328 M τ z := hz'
  have h0 : aux_sym_3667 M τ (z ()) (aux_sym_5276 hM) ≠ 0 := hz.ne_zero_of_matrix_complex_lem_12 (hθ _).2 ()
  let F := IntermediateField.adjoin aux_sym_7787 (Set.range (AuxNs4317.auxDef_13540 hM τ (z ())))
  let x : aux_sym_10374 g M → F := fun c => ⟨AuxNs4317.auxDef_13540 hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d h_step_28935
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := aux_sym_7787) (f := x) F.val) P
    have h_step_28292 : (fun c => F.val (x c)) =
        fun c => (aux_sym_3667 M τ (z ()) (aux_sym_5276 hM))⁻¹ * aux_sym_3667 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [h_step_28292, aeval_lem_22 h_step_28935] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      alg_hom_complex_iff_of_mvpoly_lem_2]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, AuxNs4317.matrixComplexDef_6] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, AuxNs4317.matrixComplexDef_6] using h) h'
    · intro h
      exact h (z ())

end aux_sym_5167.aux_sym_6953.Dual
