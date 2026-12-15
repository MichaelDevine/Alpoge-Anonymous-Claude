import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace CoreArithmeticNs476

theorem val_iff_lem_92 (b : CoreArithmeticStruct334) (core_arithmetic_eq_lem_15176 : WittSubspaceVanishingNs2) {F : Type} [Field F] (C : SmoothCurve F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, VanishesAt y f) ↔ ∀ Q ∈ IsFinPlaceAbsSchemeExistsPred Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.val_fld_5968 F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((core_arithmetic_eq_lem_15176 F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((core_arithmetic_eq_lem_15176 F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end CoreArithmeticNs476

theorem CoreArithmeticNs476 : IsCoreArithmeticEqPred328 := by
  intro b h_step_hyp_53560 h_step_hyp_16184 h_eq_hyp_8652 h_step_hyp_2156 core_arithmetic_eq_lem_15176 h_step_hyp_15508 h_step_hyp_34718 F _ _ P w O hO
  obtain ⟨h_mem_hyp_2840, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have h_subset_hyp_46 : ∀ f (a : regularOff j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ IsFinPlaceAbsSchemeExistsPred (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a matrix_eq_lem_2288
      rw [hI f a matrix_eq_lem_2288]
      exact CoreArithmeticNs476.val_iff_lem_92 b core_arithmetic_eq_lem_15176 P.C _ f
    constructor
    · intro hG
      exact h_step_hyp_53560 F P.C.field P.C.genus w O j hO hgen hj.1 _ I h_subset_hyp_46 (h_step_hyp_15508 F P w O j hO hj hG)
    · intro hD
      exact h_step_hyp_34718 F P w O j hO hj (h_step_hyp_16184 F P.C.field P.C.genus w O j hO hgen hj.1 hg _ I h_subset_hyp_46 hD)
  · obtain ⟨hu, h_step_hyp_61118, h_step_hyp_18768, log_height_le_lem_26⟩ := hP
    obtain ⟨j, hj⟩ := (b.val_fld_3682 F P.C).1 P.x
    have h_step_hyp_30152 : (j u).order < 0 := by
      by_contra h
      exact h_step_hyp_61118 ((hj.2 u).1 (not_lt.1 h))
    have matrix_linear_mem_lem_1702 : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := h_mem_hyp_2840.2 u halg
      apply h_step_hyp_61118
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : IsFinrankEventuallyPred F P.C.field 0 := ((h_eq_hyp_8652 F P.C.field).1 u matrix_linear_mem_lem_1702 hu).1
    have hg0 : P.C.genus = 0 := by
      have e1 := ((b.val_fld_2050 F P.C.field).1 _).1 hgen
      have e2 := ((b.val_fld_2050 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have h_step_hyp_2728 : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ IsFinPlaceAbsSchemeExistsPred (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (log_height_le_lem_26 p).trans (CoreArithmeticNs476.val_iff_lem_92 b core_arithmetic_eq_lem_15176 P.C _ _)
    rw [← h_step_hyp_2156 F P.C.field P.C.genus w O j hO hgen hj.1 hg0 _ u f hu h_step_hyp_30152 h_step_hyp_18768 h_step_hyp_2728]
    exact ⟨h_step_hyp_15508 F P w O j hO hj, h_step_hyp_34718 F P w O j hO hj⟩

end Arithmetic2.SmoothCurve
