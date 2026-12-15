import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleNs202

open CoreArithmeticNs3662 Filter

theorem tensor_liouville_eq_zero_lem_52 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64)
    (Q : Place k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.nat_deg_exists_lem a = 0 := by
  rw [hC.val_fld_892 k F, Q.matrix_linear_iff_lem_570 ha] at h1
  rw [hC.val_fld_892 k F, Q.matrix_linear_iff_lem_570 (inv_ne_zero ha), Q.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ha] at h2
  omega

theorem tensor_liouville_eventually_lem_74 {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, MatrixLinearNs232 k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : LinearRecurrenceNs64) (hL : MatrixLinearNs2860 U φ Φ) {Q : ∀ i, Place k (F i)}
    (hF : WittSubspaceNs64 U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.mvpoly_poly_eq_lem_20] with i hi
    rw [hf, hi, Place.artin_galois_eq_zero_lem_4]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.core_arithmetic_eq_lem_90 f, hL.hom.matrix_linear_ne_zero_lem_18 hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact tensor_liouville_eq_zero_lem_52 hC (Q i) h4 h1 h2

end Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleNs202

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 Filter

theorem tensor_liouville_eq_lem_240 : IsCoreArithmeticEqPred2118 := by
  intro hC h_step_hyp_46760 h_step_hyp_46270 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have h_step_hyp_35444 := h_step_hyp_46760 I U k₀ F₀ k F φ Φ hL
  have h_mem_hyp_4102 := h_step_hyp_46270 I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using h_mem_hyp_4102
  have h_step_hyp_30152 : ∀ P f, ∀ᶠ i in U, (Q P i).nat_deg_exists_lem (Φ i f) = P.nat_deg_exists_lem f := fun P f => by
    filter_upwards [(h_step_hyp_35444 (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have core_arithmetic_eq_lem_7230 : ∀ Q' : ∀ i, Place k (F i), WittSubspaceNs64 U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (h_step_hyp_35444 Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (Place k (F i)) := fun i => by
    have := hC.val_fld_5518 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨h_step_hyp_30152, ?_, ?_, ?_, core_arithmetic_eq_lem_7230, ?_⟩⟩
  · intro P n f
    filter_upwards [h_step_hyp_30152 P f, hL.hom.matrix_linear_iff_lem_8 f] with i ho hz
    simp only [Place.suppSumProdDef, ho, hz]
  · intro P f
    filter_upwards [(h_step_hyp_35444 (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' coeff_ne_zero_of_val_lem
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply coeff_ne_zero_of_val_lem
    apply Place.matrix_linear_eq_lem_12806
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine tensor_liouville_eventually_lem_4 U (fun i (Q' : Place k (F i)) => Q'.nat_deg_exists_lem (Φ i f) ≠ 0 → ∃ P, P.nat_deg_exists_lem f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases core_arithmetic_eq_lem_7230 Q' with hF | ⟨P, hQ⟩
    · filter_upwards [TensorLiouvilleNs202.tensor_liouville_eventually_lem_74 hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.nat_deg_exists_lem f = 0
      · filter_upwards [h_step_hyp_30152 P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
