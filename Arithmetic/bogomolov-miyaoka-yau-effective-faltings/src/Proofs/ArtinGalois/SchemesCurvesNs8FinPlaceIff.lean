import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546

noncomputable section

open NumberField IsDedekindDomain

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8

variable {L : Type} [Field L] [NumberField L]

private lemma fin_place_val_iff_of_prime_spectrum_lem (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) = 1 ↔ y ∉ P.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem L P y

private lemma fin_place_ideal_iff_of_prime_spectrum_lem_2 (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) < 1 ↔ y ∈ P.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem L P y

private lemma ideal_eq_of_prime_spectrum_fin_place_lem (P : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : FinitePlace.mk P x ≤ 1) : ∃ a s : 𝓞 L, s ∉ P.asIdeal ∧ x * (s : L) = a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (K := L) x
  · exact ⟨n, d, d.2, h⟩
  · have hd : FinitePlace.mk P ((d : 𝓞 L) : L) = 1 := (fin_place_val_iff_of_prime_spectrum_lem P _).2 d.2
    have hn : FinitePlace.mk P (n : L) ≤ 1 := FinitePlace.norm_le_one L P n
    have hmul : FinitePlace.mk P x * FinitePlace.mk P (n : L) = 1 := by
      rw [← map_mul]; exact (congrArg _ h).trans hd
    have hn1 : FinitePlace.mk P (n : L) = 1 := by
      by_contra coeff_ne_zero_of_val_lem
      have hlt : FinitePlace.mk P (n : L) < 1 := lt_of_le_of_ne hn coeff_ne_zero_of_val_lem
      have h0 : 0 ≤ FinitePlace.mk P x := apply_nonneg _ _
      nlinarith [mul_le_mul_of_nonneg_right hx (apply_nonneg (FinitePlace.mk P) (n : L))]
    exact ⟨d, n, (fin_place_val_iff_of_prime_spectrum_lem P n).1 hn1, h⟩

private lemma fin_place_lt_of_prime_spectrum_lem {F : Type} [Field F] [Algebra F L] (P : HeightOneSpectrum (𝓞 L)) {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {x : L} (hx : FinitePlace.mk P x ≤ 1) :
    FinitePlace.mk P (σ x - x) < 1 := by
  obtain ⟨a, s, hs, hxs⟩ := ideal_eq_of_prime_spectrum_fin_place_lem P hx
  have hcoe : ∀ y : 𝓞 L, ((σ • y : 𝓞 L) : L) = σ (y : L) := fun y => rfl
  have h_ne_zero_hyp_1246 : σ • s ∉ P.asIdeal := fun h => hs (by
    have := P.asIdeal.sub_mem h (hσ s); simpa using this)
  have hu : (σ • a) * s - a * (σ • s) ∈ P.asIdeal := by
    have := P.asIdeal.sub_mem (P.asIdeal.mul_mem_right s (hσ a)) (P.asIdeal.mul_mem_left a (hσ s))
    convert this using 1; ring
  have h_eq_hyp_322 : (σ x - x) * ((s : L) * ((σ • s : 𝓞 L) : L)) = (((σ • a) * s - a * (σ • s) : 𝓞 L) : L) := by
    have h2 : σ x * σ (s : L) = σ (a : L) := by rw [← map_mul, hxs]
    push_cast [hcoe]
    rw [← h2]; linear_combination (-σ (s : L)) * hxs
  have h1 := congrArg (FinitePlace.mk P) h_eq_hyp_322
  rw [map_mul, map_mul, (fin_place_val_iff_of_prime_spectrum_lem P s).2 hs, (fin_place_val_iff_of_prime_spectrum_lem P _).2 h_ne_zero_hyp_1246, mul_one, mul_one] at h1
  rw [h1]
  exact (fin_place_ideal_iff_of_prime_spectrum_lem_2 P _).2 hu

theorem galois_eq_lem_20 : FinPlaceGaloisIdealStruct4 := by
  intro F L R _ _ _ _ _ _ _ _ n χ B w h_step_hyp_49662 h_eventually_hyp_104
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.maximalIdeal.asIdeal P (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) w.maximalIdeal.asIdeal P,
    Subgroup.card_eq_one, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have h_ne_hyp_196 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, h_ne_hyp_196⟩
  have core_arithmetic_eq_lem_15176 : FinitePlace.mk Q ∈ MatrixLinearNs110.InjSurjStruct L {w} :=
    ⟨w, rfl, by rw [FinitePlace.maximalIdeal_mk]; exact hP.over.symm⟩
  refine (h_step_hyp_49662 σ).2 fun i f => ?_
  obtain ⟨i', hi'⟩ := (h_step_hyp_49662 σ).1 i
  by_cases h : i' = i
  · subst h; exact hi' f
  · exfalso
    obtain ⟨g, hgB, hg⟩ := ((h_eventually_hyp_104 _ core_arithmetic_eq_lem_15176) i).2 i' h
    have hlt := fin_place_lt_of_prime_spectrum_lem Q hσ (((h_eventually_hyp_104 _ core_arithmetic_eq_lem_15176) i).1 g hgB)
    rw [hi', ← map_neg_eq_map, neg_sub] at hlt
    exact absurd hg hlt.ne

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
