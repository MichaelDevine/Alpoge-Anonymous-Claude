import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs1437

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def aux_sym_277 (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def aux_sym_10904 (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma aux_lem_6547 (w : FinitePlace E) : 0 < aux_sym_10904 (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma alg_hom_eq_of_place_lem (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = aux_sym_277 w a ^ aux_sym_10904 (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def placeIdealDef (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def aux_sym_325 (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (placeIdealDef (E := E) l q)

lemma aux_iff_lem_1343 (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ aux_sym_325 l ↔ aux_sym_277 w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold aux_sym_277
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold aux_sym_277
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma finrank_sum_of_place_lem (l : FinitePlace F) :
    ∑ w ∈ aux_sym_325 (E := E) l, aux_sym_10904 (F := F) w = finrank F E := by
  unfold aux_sym_325
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold aux_sym_10904
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end AuxNs1437

theorem aux_lem_8952 : AuxNs1437 := by
  intro F E _ _ _ _ _
  exact ⟨AuxNs1437.aux_sym_277, AuxNs1437.aux_sym_10904, AuxNs1437.aux_lem_6547, AuxNs1437.alg_hom_eq_of_place_lem,
    fun l => ⟨AuxNs1437.aux_sym_325 l, AuxNs1437.aux_iff_lem_1343 l, AuxNs1437.finrank_sum_of_place_lem l⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs9
