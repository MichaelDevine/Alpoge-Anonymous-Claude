import Proofs.Galois.GaloisNumberFieldPlace3

noncomputable section

open NumberField IsDedekindDomain

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84

variable {L : Type} [Field L] [NumberField L]

private lemma place_iff_lem (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) = 1 ↔ y ∉ P.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem L P y

private lemma place_iff_lem_4 (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) < 1 ↔ y ∈ P.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem L P y

private lemma aux_eq_lem_2832 (P : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : FinitePlace.mk P x ≤ 1) : ∃ a s : 𝓞 L, s ∉ P.asIdeal ∧ x * (s : L) = a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (K := L) x
  · exact ⟨n, d, d.2, h⟩
  · have hd : FinitePlace.mk P ((d : 𝓞 L) : L) = 1 := (place_iff_lem P _).2 d.2
    have hn : FinitePlace.mk P (n : L) ≤ 1 := FinitePlace.norm_le_one L P n
    have hmul : FinitePlace.mk P x * FinitePlace.mk P (n : L) = 1 := by
      rw [← map_mul]; exact (congrArg _ h).trans hd
    have hn1 : FinitePlace.mk P (n : L) = 1 := by
      by_contra aux_sym_8036
      have hlt : FinitePlace.mk P (n : L) < 1 := lt_of_le_of_ne hn aux_sym_8036
      have h0 : 0 ≤ FinitePlace.mk P x := apply_nonneg _ _
      nlinarith [mul_le_mul_of_nonneg_right hx (apply_nonneg (FinitePlace.mk P) (n : L))]
    exact ⟨d, n, (place_iff_lem P n).1 hn1, h⟩

private lemma place_lt_of_alg_hom_lem {F : Type} [Field F] [Algebra F L] (P : HeightOneSpectrum (𝓞 L)) {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {x : L} (hx : FinitePlace.mk P x ≤ 1) :
    FinitePlace.mk P (σ x - x) < 1 := by
  obtain ⟨a, s, hs, hxs⟩ := aux_eq_lem_2832 P hx
  have hcoe : ∀ y : 𝓞 L, ((σ • y : 𝓞 L) : L) = σ (y : L) := fun y => rfl
  have h_step_34880 : σ • s ∉ P.asIdeal := fun h => hs (by
    have := P.asIdeal.sub_mem h (hσ s); simpa using this)
  have hu : (σ • a) * s - a * (σ • s) ∈ P.asIdeal := by
    have := P.asIdeal.sub_mem (P.asIdeal.mul_mem_right s (hσ a)) (P.asIdeal.mul_mem_left a (hσ s))
    convert this using 1; ring
  have h_step_2030 : (σ x - x) * ((s : L) * ((σ • s : 𝓞 L) : L)) = (((σ • a) * s - a * (σ • s) : 𝓞 L) : L) := by
    have h2 : σ x * σ (s : L) = σ (a : L) := by rw [← map_mul, hxs]
    push_cast [hcoe]
    rw [← h2]; linear_combination (-σ (s : L)) * hxs
  have h1 := congrArg (FinitePlace.mk P) h_step_2030
  rw [map_mul, map_mul, (place_iff_lem P s).2 hs, (place_iff_lem P _).2 h_step_34880, mul_one, mul_one] at h1
  rw [h1]
  exact (place_iff_lem_4 P _).2 hu

theorem aux_lem_32543 : galoisNumberFieldPlaceDef_5 := by
  intro F L R _ _ _ _ _ _ _ _ n χ B w h_step_43967 h_step_24763
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.maximalIdeal.asIdeal P (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) w.maximalIdeal.asIdeal P,
    Subgroup.card_eq_one, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have h_step_22978 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, h_step_22978⟩
  have aux_sym_6589 : FinitePlace.mk Q ∈ aux_sym_279.aux_sym_325 L {w} :=
    ⟨w, rfl, by rw [FinitePlace.maximalIdeal_mk]; exact hP.over.symm⟩
  refine (h_step_43967 σ).2 fun i f => ?_
  obtain ⟨i', hi'⟩ := (h_step_43967 σ).1 i
  by_cases h : i' = i
  · subst h; exact hi' f
  · exfalso
    obtain ⟨g, hgB, hg⟩ := ((h_step_24763 _ aux_sym_6589) i).2 i' h
    have hlt := place_lt_of_alg_hom_lem Q hσ (((h_step_24763 _ aux_sym_6589) i).1 g hgB)
    rw [hi', ← map_neg_eq_map, neg_sub] at hlt
    exact absurd hg hlt.ne

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
