import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open NumberField Module Real MatrixLinearNs110

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma artin_galois_eq_of_fin_place_lem_10 {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ InjSurjStruct E {w})
    (h' : v ∈ InjSurjStruct E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma artin_galois_iff_of_fin_place_lem {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ InjSurjStruct E X ↔ ∃ w ∈ X, v ∈ InjSurjStruct E {w} := by
  simp [InjSurjStruct]

private lemma fin_place_subset_lem (X Y : Set (FinitePlace F)) : InjSurjStruct E (X ∪ Y) = InjSurjStruct E X ∪ InjSurjStruct E Y := by
  ext v
  simp only [InjSurjStruct, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma witt_subspace_prop_lem_94 {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : InjSurjStruct E X ⊆ InjSurjStruct E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma artin_galois_le_of_fin_place_lem (hR : CoreArithmeticNs102) {v : FinitePlace E} {w : FinitePlace F}
    (core_arithmetic_eq_lem_15176 : v ∈ InjSurjStruct E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', deriv_coeff_nat_deg_le_lem_6⟩ := (hR E v).2 F
  obtain rfl := artin_galois_eq_of_fin_place_lem_10 hv' core_arithmetic_eq_lem_15176
  rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma abs_le_of_fin_place_lem_2 [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, h_exists_hyp_286, polynomial_rings_eq_lem_496⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with h_step_hyp_45322
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← h_step_hyp_45322, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 polynomial_rings_eq_lem_496)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, h_ideal_hyp_142, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have h_le_hyp_8214 : b ∈ P := Ideal.le_of_dvd hdvd h_exists_hyp_286
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) h_le_hyp_8214
  have h_step_hyp_57022 : t ∈ w.maximalIdeal.asIdeal := by
    rw [h_ideal_hyp_142.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 h_step_hyp_57022).ne

private lemma fin_place_finrank_abs_ne_lem (hA : Curves.FinPlaceFinrankLogStruct6) {N : ℕ} (hN : 0 < N) :
    finrank F E * primeSum {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_hyp_62672 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 h_step_hyp_62672),
      FinitePlace.prod_eq_inv_abs_norm h_step_hyp_62672, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport h_step_hyp_62672).subset fun v core_arithmetic_eq_lem_15176 => ?_
    intro h1
    apply core_arithmetic_eq_lem_15176
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem artin_galois_eq_lem_4398 : IsArtinGaloisEqPred1814 := by
  intro hP h_step_hyp_56438 hA hR F E _ _ _ _ _ _ S N hS hN
  have mvpoly_poly_ideal_exists_lem_42 := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ InjSurjStruct E {w} := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ InjSurjStruct E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := artin_galois_iff_of_fin_place_lem.1 core_arithmetic_eq_lem_15176
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose deriv_norm_eventually_lem h_le_hyp_3274 h_lt_hyp_862 h_step_hyp_15768 h_step_hyp_35988 using fun w : FinitePlace F => (hR F w).1
  set CombinatoricsGraphNs734 : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with h_step_hyp_40442
  set MatrixLinearNs2180 : Set (FinitePlace F) := S ∪ CombinatoricsGraphNs734 with h_step_hyp_5526
  set IsArtinGaloisEqPred166 : Set (FinitePlace F) :=
    {w | w ∉ MatrixLinearNs2180 ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with h_step_hyp_40766
  have val_fld_4070 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_finite_hyp_134 : CombinatoricsGraphNs734.Finite := FinitePlace.hasFiniteMulSupport val_fld_4070
  have h_finite_hyp_70 : MatrixLinearNs2180.Finite := hS.union h_finite_hyp_134
  have h_finite_hyp_116 : IsArtinGaloisEqPred166.Finite := (abs_le_of_fin_place_lem_2 (F := F) (E := E)).subset fun w hw => hw.2
  have h_disjoint_hyp_42 : Disjoint MatrixLinearNs2180 IsArtinGaloisEqPred166 := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => Place.logNorm (.inr v) with h_step_hyp_52982
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := InjSurjStruct E MatrixLinearNs2180 with h_step_hyp_60346
  set B := InjSurjStruct E IsArtinGaloisEqPred166 with h_step_hyp_21066
  have h_finite_hyp_14 : A.Finite := (hP.2.2.1 F E).2.1 MatrixLinearNs2180 h_finite_hyp_70
  have h_supp_finite_hyp_4 : B.Finite := (hP.2.2.1 F E).2.1 IsArtinGaloisEqPred166 h_finite_hyp_116
  have h_mem_hyp_4290 : ∀ v ∈ B, below v ∈ IsArtinGaloisEqPred166 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨w, hw, hvw⟩ := artin_galois_iff_of_fin_place_lem.1 core_arithmetic_eq_lem_15176
    rwa [artin_galois_eq_of_fin_place_lem_10 (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v h_det_lt_hyp_2 h_step_hyp_54058 => ?_
    obtain ⟨w, hw, hvw⟩ := artin_galois_iff_of_fin_place_lem.1 h_det_lt_hyp_2
    have := h_mem_hyp_4290 v h_step_hyp_54058
    rw [artin_galois_eq_of_fin_place_lem_10 (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (deriv_norm_eventually_lem (below v))) := by
    intro v a ha
    have h := mvpoly_poly_ideal_exists_lem_42 (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact artin_galois_le_of_fin_place_lem hR (hbelow v) (h_step_hyp_35988 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, h_step_hyp_15912, h_step_hyp_38276⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (h_step_hyp_38276 x hvx)
    simp only [h_step_hyp_52982]
    linarith
  have h_step_hyp_18636 : ∀ v : FinitePlace E, 0 < v (algebraMap F E (deriv_norm_eventually_lem (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (h_le_hyp_3274 _))
  have h_step_hyp_17720 : ∀ v : FinitePlace E, v (algebraMap F E (deriv_norm_eventually_lem (below v))) ≤ 1 :=
    fun v => (mvpoly_poly_ideal_exists_lem_42 (below v) v (hbelow v) _).1.2 (h_lt_hyp_862 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (deriv_norm_eventually_lem (below v)))) with h_step_hyp_42056
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [h_step_hyp_42056]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (h_step_hyp_17720 v))
  have h_supp_eq_hyp_18 : (Function.support u).Finite := h_supp_finite_hyp_4.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with h_step_hyp_53444
  have h_step_hyp_61688 : ∀ v ∈ A, c v = ℓ v := by
    intro v core_arithmetic_eq_lem_15176
    have h_step_hyp_54058 : v ∉ B := Set.disjoint_left.1 hdisj core_arithmetic_eq_lem_15176
    simp [h_step_hyp_53444, h_step_hyp_42056, core_arithmetic_eq_lem_15176, h_step_hyp_54058]
  have h_eq_hyp_5226 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (deriv_norm_eventually_lem (below v)))) := by
    intro v core_arithmetic_eq_lem_15176
    have h_det_lt_hyp_2 : v ∉ A := Set.disjoint_right.1 hdisj core_arithmetic_eq_lem_15176
    simp [h_step_hyp_53444, h_step_hyp_42056, core_arithmetic_eq_lem_15176, h_det_lt_hyp_2]
  have h_mem_hyp_2236 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v h_det_lt_hyp_2 h_step_hyp_54058
    simp [h_step_hyp_53444, h_step_hyp_42056, h_det_lt_hyp_2, h_step_hyp_54058]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (h_finite_hyp_14.union h_supp_finite_hyp_4).subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact core_arithmetic_eq_lem_15176 (h_mem_hyp_2236 v h.1 h.2)
  · intro h
    refine h_step_hyp_61688 v ?_
    rcases h with h | h
    · exact witt_subspace_prop_lem_94 Set.subset_union_left h
    · refine artin_galois_iff_of_fin_place_lem.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (mvpoly_poly_ideal_exists_lem_42 (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro h_step_hyp_50286
    by_cases h_det_lt_hyp_2 : v ∈ A
    · rw [h_step_hyp_61688 v h_det_lt_hyp_2]; exact hℓ v
    by_cases h_step_hyp_54058 : v ∈ B
    · rw [h_eq_hyp_5226 v h_step_hyp_54058]
      obtain ⟨ϖ, h_ne_zero_hyp_1776, h_step_hyp_49914, h_step_hyp_15912, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := h_step_hyp_50286 ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact h_step_hyp_49914)
      have := Real.log_le_log (FinitePlace.pos_iff.2 h_ne_zero_hyp_1776) (hb.le.trans hbu)
      simp only [h_step_hyp_52982]
      linarith
    · rw [h_mem_hyp_2236 v h_det_lt_hyp_2 h_step_hyp_54058]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have h_ne_zero_hyp_166 : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases h_det_lt_hyp_2 : v ∈ A
    · rw [h_step_hyp_61688 v h_det_lt_hyp_2]
      have := Real.log_nonpos h_ne_zero_hyp_166.le hva.le
      simp only [h_step_hyp_52982]
      linarith
    by_cases h_step_hyp_54058 : v ∈ B
    · rw [h_eq_hyp_5226 v h_step_hyp_54058]
      have := Real.log_le_log h_ne_zero_hyp_166 (hK1 v a hva)
      simp only [h_step_hyp_52982]
      linarith
    · rw [h_mem_hyp_2236 v h_det_lt_hyp_2 h_step_hyp_54058]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [h_step_hyp_52982] at this
      linarith
  · have h_eq_hyp_1174 := h_step_hyp_56438 F E (MatrixLinearNs2180 ∪ IsArtinGaloisEqPred166) (h_finite_hyp_70.union h_finite_hyp_116) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [fin_place_subset_lem] at h_eq_hyp_1174
    have h_step_hyp_4174 : primeSum (A ∪ B) = primeSum A + primeSum B := finsum_mem_union hdisj h_finite_hyp_14 h_supp_finite_hyp_4
    have hpT : primeSum (MatrixLinearNs2180 ∪ IsArtinGaloisEqPred166) = primeSum MatrixLinearNs2180 + primeSum IsArtinGaloisEqPred166 :=
      finsum_mem_union h_disjoint_hyp_42 h_finite_hyp_70 h_finite_hyp_116
    have h_le_hyp_14052 : primeSum MatrixLinearNs2180 ≤ primeSum S + primeSum CombinatoricsGraphNs734 := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS h_finite_hyp_134
      have h0 := (hP.1 F (S ∩ CombinatoricsGraphNs734) (S ∩ CombinatoricsGraphNs734)).1
      simp only [primeSum] at h0 ⊢
      linarith
    have h_log_hyp_526 := hA F E IsArtinGaloisEqPred166 u h_finite_hyp_116 hu0 h_supp_eq_hyp_18 fun w hw => ⟨deriv_norm_eventually_lem w, h_le_hyp_3274 w, h_lt_hyp_862 w, fun v core_arithmetic_eq_lem_15176 => by
      have h_step_hyp_54058 : v ∈ B := artin_galois_iff_of_fin_place_lem.2 ⟨w, hw, core_arithmetic_eq_lem_15176⟩
      rw [artin_galois_eq_of_fin_place_lem_10 core_arithmetic_eq_lem_15176 (hbelow v)]
      simp [h_step_hyp_42056, h_step_hyp_54058]⟩
    have hN' := fin_place_finrank_abs_ne_lem (F := F) (E := E) hA hN
    have h_step_hyp_53576 : ∑ᶠ v, A.indicator ℓ v = primeSum A := (finsum_mem_def _ _).symm
    have h_step_hyp_24618 : ∑ᶠ v, B.indicator ℓ v = primeSum B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = primeSum A + primeSum B - ∑ᶠ v, u v := by
      simp only [h_step_hyp_53444, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, h_step_hyp_53576, h_step_hyp_24618]
      · exact h_finite_hyp_14.subset (Set.support_indicator_subset)
      · exact h_supp_finite_hyp_4.subset (Set.support_indicator_subset)
      · exact (h_finite_hyp_14.union h_supp_finite_hyp_4).subset fun v core_arithmetic_eq_lem_15176 => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at core_arithmetic_eq_lem_15176
      · exact h_supp_eq_hyp_18
    have hmul : (finrank F E : ℝ) * primeSum MatrixLinearNs2180 ≤ finrank F E * (primeSum S + primeSum CombinatoricsGraphNs734) :=
      mul_le_mul_of_nonneg_left h_le_hyp_14052 (Nat.cast_nonneg _)
    rw [hc]
    rw [h_step_hyp_4174, hpT] at h_eq_hyp_1174
    nlinarith

end Arithmetic2.MilnorWood.Cone
