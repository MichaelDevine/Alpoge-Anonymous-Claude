import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace WittSubspaceNs524
open NumberField IsDedekindDomain

theorem fin_place_ideal_norm_mem_of_prime_spectrum_lem_2 {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    primeSum (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem fin_place_ideal_norm_mem_of_prime_spectrum_lem {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeSum ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [fin_place_ideal_norm_mem_of_prime_spectrum_lem_2, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem artin_galois_eq_lem_7680 (hF : FinrankStruct116) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : IsFinrankEventuallyPred k K g) (h' : IsFinrankEventuallyPred k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end WittSubspaceNs524

theorem witt_subspace_eq_lem_1544 : IsCoreArithmeticEqPred2146 := by
  classical
  intro hFG h_le_hyp_5486 hW h_computable_hyp_72 hCE h_step_hyp_47186 hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht h_step_hyp_26672 m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have h_mem_hyp_1704 : C.genus = g :=
      WittSubspaceNs524.artin_galois_eq_lem_7680 hFG (hW F C).2.2.1 ((h_le_hyp_5486 F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (h_computable_hyp_72 F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have h_step_hyp_58940 : C.IsPolyPrimeSpectrumIdealMemPred (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (h_le_hyp_5486 F C.field K e g).2.1 _ (h_step_hyp_26672 _ hw)
      rw [← h_mem_hyp_1704] at hr'
      exact (h_step_hyp_47186 F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr h_mem_hyp_1704 hx h_step_hyp_58940 m hm
    rwa [(h_le_hyp_5486 F C.field K e g).2.2 j, ← WittSubspaceNs524.fin_place_ideal_norm_mem_of_prime_spectrum_lem_2] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx h_step_hyp_58940 m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [WittSubspaceNs524.fin_place_ideal_norm_mem_of_prime_spectrum_lem] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (h_step_hyp_47186 F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (h_step_hyp_58940 _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end Arithmetic2.SmoothCurve
