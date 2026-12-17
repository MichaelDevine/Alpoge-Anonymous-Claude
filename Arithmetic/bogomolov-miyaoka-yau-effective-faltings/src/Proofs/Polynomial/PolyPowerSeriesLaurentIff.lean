import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs910

theorem aux_iff_lem_328 (b : AuxStruct230) (aux_sym_6589 : AuxNs5088) {F : Type} [Field F] (C : AuxNs2369 F)
    (Δ : Set C.X) (f : C.field) :
    (∀ y ∈ Δ, AuxNs4283 y f) ↔ ∀ Q ∈ aux_decl_41 Δ, Q.valuation f < 1 := by
  obtain ⟨-, e, he⟩ := b.aux_sym_9771 F C
  constructor
  · rintro h Q ⟨y, hy, hQ⟩
    exact ((aux_sym_6589 F C y Q hQ).1 f).1 (h y hy)
  · intro h y hy
    exact ((aux_sym_6589 F C y (e y).1 (he y).1).1 f).2 (h _ ⟨y, hy, (he y).1⟩)

end AuxNs910

theorem AuxNs910 : auxDef_1668 := by
  intro b h_step_47409 h_step_14264 h_step_49374 h_step_1857 aux_sym_6589 h_step_13689 h_step_30593 F _ _ P w O hO
  obtain ⟨h_step_36822, -, hgen, -⟩ := b.words' F P.C
  refine ⟨fun j I hg hj hI => ?_, fun u f hP => ?_⟩
  · have h_step_8570 : ∀ f (a : regularOff_2 j), j f = a.1 →
        (a ∈ I ↔ ∀ Q ∈ aux_decl_41 (P.Δ : Set P.C.X), Q.valuation f < 1) := by
      intro f a aux_sym_8343
      rw [hI f a aux_sym_8343]
      exact AuxNs910.aux_iff_lem_328 b aux_sym_6589 P.C _ f
    constructor
    · intro hG
      exact h_step_47409 F P.C.field P.C.aux_sym_2928 w O j hO hgen hj.1 _ I h_step_8570 (h_step_13689 F P w O j hO hj hG)
    · intro hD
      exact h_step_30593 F P w O j hO hj (h_step_14264 F P.C.field P.C.aux_sym_2928 w O j hO hgen hj.1 hg _ I h_step_8570 hD)
  · obtain ⟨hu, h_step_54074, h_step_16576, aux_sym_2075⟩ := hP
    obtain ⟨j, hj⟩ := (b.aux_sym_6148 F P.C).1 P.x
    have h_step_26621 : (j u).order < 0 := by
      by_contra h
      exact h_step_54074 ((hj.2 u).1 (not_lt.1 h))
    have aux_sym_6778 : Transcendental F u := by
      intro halg
      obtain ⟨c, hc⟩ := h_step_36822.2 u halg
      apply h_step_54074
      rw [← hc]
      refine (hj.2 _).1 ?_
      rw [AlgHom.commutes]
      have hC : (algebraMap F (LaurentSeries F)) c = HahnSeries.C c := by
        rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      rw [hC, HahnSeries.order_C]
    have h0 : auxDef_11259 F P.C.field 0 := ((h_step_49374 F P.C.field).1 u aux_sym_6778 hu).1
    have hg0 : P.C.aux_sym_2928 = 0 := by
      have e1 := ((b.aux_sym_3531 F P.C.field).1 _).1 hgen
      have e2 := ((b.aux_sym_3531 F P.C.field).1 _).1 h0
      exact e1.2.symm.trans e2.2
    have h_step_2352 : ∀ p : Polynomial F, f ∣ p ↔
        ∀ Q ∈ aux_decl_41 (P.Δ : Set P.C.X), Q.valuation (Polynomial.aeval u p) < 1 := fun p =>
      (aux_sym_2075 p).trans (AuxNs910.aux_iff_lem_328 b aux_sym_6589 P.C _ _)
    rw [← h_step_1857 F P.C.field P.C.aux_sym_2928 w O j hO hgen hj.1 hg0 _ u f hu h_step_26621 h_step_16576 h_step_2352]
    exact ⟨h_step_13689 F P w O j hO hj, h_step_30593 F P w O j hO hj⟩

end aux_sym_5167.AuxNs2369
