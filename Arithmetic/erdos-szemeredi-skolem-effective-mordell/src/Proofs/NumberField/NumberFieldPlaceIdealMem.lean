import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3173
open NumberField IsDedekindDomain

theorem place_ideal_mem_of_finset_lem {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    primeSum_2 (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum_2, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem place_ideal_mem_of_number_field_lem {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeSum_2 ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [place_ideal_mem_of_finset_lem, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem aux_eq_lem_12212 (hF : finrankSubalgebraDef) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : auxDef_11259 k K g) (h' : auxDef_11259 k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end AuxNs3173

theorem aux_lem_14569 : auxDef_10184 := by
  classical
  intro hFG h_step_19766 hW h_step_40647 hCE h_step_41706 hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht h_step_23599 m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have h_step_21196 : C.aux_sym_2928 = g :=
      AuxNs3173.aux_eq_lem_12212 hFG (hW F C).2.2.1 ((h_step_19766 F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (h_step_40647 F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have h_step_52168 : C.finsetDef_191 (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (h_step_19766 F C.field K e g).2.1 _ (h_step_23599 _ hw)
      rw [← h_step_21196] at hr'
      exact (h_step_41706 F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr h_step_21196 hx h_step_52168 m hm
    rwa [(h_step_19766 F C.field K e g).2.2 j, ← AuxNs3173.place_ideal_mem_of_finset_lem] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx h_step_52168 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [AuxNs3173.place_ideal_mem_of_number_field_lem] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (h_step_41706 F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (h_step_52168 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end aux_sym_5167.AuxNs2369
