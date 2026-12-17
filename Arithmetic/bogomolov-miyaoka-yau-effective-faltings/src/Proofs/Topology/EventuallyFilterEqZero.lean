import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6225.AuxNs96.EventuallyFilterNs8

open AuxNs6291 Filter

theorem aux_eq_zero_lem_1259 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638)
    (Q : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.aux_sym_61 a = 0 := by
  rw [hC.aux_sym_1768 k F, Q.aux_iff_lem_967 ha] at h1
  rw [hC.aux_sym_1768 k F, Q.aux_iff_lem_967 (inv_ne_zero ha), Q.aux_eq_lem_15486 hC.aux_sym_7194 ha] at h2
  omega

theorem eventually_eq_zero_lem_4 {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, AuxNs699 k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : AuxNs2638) (hL : AuxNs6770 U φ Φ) {Q : ∀ i, aux_sym_9762 k (F i)}
    (hF : aux_sym_311 U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).aux_sym_61 (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.aux_sym_256] with i hi
    rw [hf, hi, aux_sym_9762.aux_sym_210]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.aux_decl_130 f, hL.hom.aux_sym_356 hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact aux_eq_zero_lem_1259 hC (Q i) h4 h1 h2

end aux_sym_5167.AuxNs6225.AuxNs96.EventuallyFilterNs8

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291 Filter

theorem aux_lem_8139 : auxDef_10075 := by
  intro hC h_step_41315 h_step_40855 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have h_step_31245 := h_step_41315 I U k₀ F₀ k F φ Φ hL
  have h_step_52683 := h_step_40855 I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using h_step_52683
  have h_step_26621 : ∀ P f, ∀ᶠ i in U, (Q P i).aux_sym_61 (Φ i f) = P.aux_sym_61 f := fun P f => by
    filter_upwards [(h_step_31245 (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have aux_sym_3246 : ∀ Q' : ∀ i, aux_sym_9762 k (F i), aux_sym_311 U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (h_step_31245 Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (aux_sym_9762 k (F i)) := fun i => by
    have := hC.fld_2430 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨h_step_26621, ?_, ?_, ?_, aux_sym_3246, ?_⟩⟩
  · intro P n f
    filter_upwards [h_step_26621 P f, hL.hom.aux_iff_lem_18 f] with i ho hz
    simp only [aux_sym_9762.aux_decl_218, ho, hz]
  · intro P f
    filter_upwards [(h_step_31245 (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' aux_sym_8036
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply aux_sym_8036
    apply aux_sym_9762.aux_eq_lem_15170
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
    refine eventually_lem_2 U (fun i (Q' : aux_sym_9762 k (F i)) => Q'.aux_sym_61 (Φ i f) ≠ 0 → ∃ P, P.aux_sym_61 f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases aux_sym_3246 Q' with hF | ⟨P, hQ⟩
    · filter_upwards [EventuallyFilterNs8.eventually_eq_zero_lem_4 hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.aux_sym_61 f = 0
      · filter_upwards [h_step_26621 P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end aux_sym_5167.AuxNs6225.AuxNs96
