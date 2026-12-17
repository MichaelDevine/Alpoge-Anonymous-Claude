import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open NumberField Module Real aux_sym_279

section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

private lemma eq_of_place_lem_21 {v : FinitePlace E} {w w' : FinitePlace F} (h : v ∈ aux_sym_325 E {w})
    (h' : v ∈ aux_sym_325 E {w'}) : w = w' := by
  obtain ⟨a, ha, hva⟩ := h
  obtain ⟨b, hb, hvb⟩ := h'
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hva.symm.trans hvb))

private lemma iff_of_place_lem_2 {X : Set (FinitePlace F)} {v : FinitePlace E} :
    v ∈ aux_sym_325 E X ↔ ∃ w ∈ X, v ∈ aux_sym_325 E {w} := by
  simp [aux_sym_325]

private lemma eq_of_place_lem_65 (X Y : Set (FinitePlace F)) : aux_sym_325 E (X ∪ Y) = aux_sym_325 E X ∪ aux_sym_325 E Y := by
  ext v
  simp only [aux_sym_325, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

private lemma aux_lem_2738 {X Y : Set (FinitePlace F)} (h : X ⊆ Y) : aux_sym_325 E X ⊆ aux_sym_325 E Y :=
  fun _ ⟨w, hw, e⟩ => ⟨w, h hw, e⟩

private lemma alg_hom_le_of_place_lem (hR : AuxNs206) {v : FinitePlace E} {w : FinitePlace F}
    (aux_sym_6589 : v ∈ aux_sym_325 E {w}) {a b : F} (hab : w a ≤ w b) : v (algebraMap F E a) ≤ v (algebraMap F E b) := by
  obtain ⟨w', k, -, hv', aux_sym_5406⟩ := (hR E v).2 F
  obtain rfl := eq_of_place_lem_21 hv' aux_sym_6589
  rw [aux_sym_5406, aux_sym_5406]
  exact pow_le_pow_left₀ (apply_nonneg _ _) hab k

private lemma aux_lem_20938 [IsGalois F E] :
    {w : FinitePlace F | ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal}.Finite := by
  obtain ⟨b, h_step_33701, aux_sym_989⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))
  set t : 𝓞 F := RingOfIntegers.norm F b with h_step_40009
  have ht : t ≠ 0 := by
    intro h
    have h' : Algebra.norm F (b : E) = 0 := by
      rw [← RingOfIntegers.coe_norm, ← h_step_40009, h]
      rfl
    exact (Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 aux_sym_989)) h'
  refine (FinitePlace.hasFiniteMulSupport_int ht).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq, Algebra.IsUnramifiedIn, not_forall] at hw
  obtain ⟨P, hP, h_step_53634, hunr⟩ := hw
  have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 E) := dvd_differentIdeal_iff.2 hunr
  have h_step_29513 : b ∈ P := Ideal.le_of_dvd hdvd h_step_33701
  have htP : algebraMap (𝓞 F) (𝓞 E) t ∈ P := Ideal.mem_of_dvd P (RingOfIntegers.dvd_norm F b) h_step_29513
  have h_step_50472 : t ∈ w.maximalIdeal.asIdeal := by
    rw [h_step_53634.over]
    exact Ideal.mem_comap.2 htP
  rw [Function.mem_mulSupport, ← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact ((FinitePlace.norm_lt_one_iff_mem _ _ t).2 h_step_50472).ne

private lemma place_finrank_le_lem_8 (hA : AuxNs6255.numberFieldPlaceFinrankDef_71) {N : ℕ} (hN : 0 < N) :
    finrank F E * primeSum_2 {w : FinitePlace F | w (N : F) ≠ 1} ≤ finrank ℚ E * log N := by
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_55487 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  have hle : ∀ {K : Type} [Field K] [NumberField K] (v : FinitePlace K), v (N : K) ≤ 1 := by
    intro K _ _ v
    rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 K) K) N]
    exact FinitePlace.norm_le_one K v.maximalIdeal (N : 𝓞 K)
  have hsum : ∑ᶠ v : FinitePlace E, -log (v (N : E)) = finrank ℚ E * log N := by
    rw [finsum_neg_distrib, ← Real.log_finprod (fun v => FinitePlace.pos_iff.2 h_step_55487),
      FinitePlace.prod_eq_inv_abs_norm h_step_55487, ← map_natCast (algebraMap ℚ E) N, Algebra.norm_algebraMap]
    simp [Real.log_inv, Real.log_pow]
  rw [← hsum]
  refine hA F E _ _ (FinitePlace.hasFiniteMulSupport hNF) ?_ ?_ ?_
  · intro v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (hle v))
  · refine (FinitePlace.hasFiniteMulSupport h_step_55487).subset fun v aux_sym_6589 => ?_
    intro h1
    apply aux_sym_6589
    simp [h1]
  · intro w hw
    exact ⟨N, hNF, lt_of_le_of_ne (hle w) hw, fun v _ => by rw [map_natCast]⟩

end

theorem aux_lem_14279 : auxDef_11536 := by
  intro hP h_step_49945 hA hR F E _ _ _ _ _ _ S N hS hN
  have aux_sym_10764 := (hP.2.2.1 F E).2.2
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ aux_sym_325 E {w} := by
    intro v
    have aux_sym_6589 : v ∈ aux_sym_325 E (Set.univ : Set (FinitePlace F)) := (hP.2.2.1 F E).1 ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := iff_of_place_lem_2.1 aux_sym_6589
    exact ⟨w, hw⟩
  choose below hbelow using hbelow
  choose aux_sym_4795 h_step_11958 h_step_21518 h_step_13918 h_step_31751 using fun w : FinitePlace F => (hR F w).1
  set aux_sym_7322 : Set (FinitePlace F) := {w | w (N : F) ≠ 1} with h_step_35707
  set aux_sym_8380 : Set (FinitePlace F) := S ∪ aux_sym_7322 with h_step_4855
  set auxDef_1317 : Set (FinitePlace F) :=
    {w | w ∉ aux_sym_8380 ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) w.maximalIdeal.asIdeal} with h_step_36014
  have aux_sym_6804 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_33156 : aux_sym_7322.Finite := FinitePlace.hasFiniteMulSupport aux_sym_6804
  have h_step_20817 : aux_sym_8380.Finite := hS.union h_step_33156
  have h_step_28808 : auxDef_1317.Finite := (aux_lem_20938 (F := F) (E := E)).subset fun w hw => hw.2
  have h_step_50356 : Disjoint aux_sym_8380 auxDef_1317 := Set.disjoint_left.2 fun w hw hw' => hw'.1 hw
  set ℓ : FinitePlace E → ℝ := fun v => aux_sym_9762.aux_sym_4393 (.inr v) with h_step_46911
  have hℓ : ∀ v, 0 ≤ ℓ v := fun v => Real.log_natCast_nonneg _
  set A := aux_sym_325 E aux_sym_8380 with h_step_53407
  set B := aux_sym_325 E auxDef_1317 with h_step_18648
  have h_step_2914 : A.Finite := (hP.2.2.1 F E).2.1 aux_sym_8380 h_step_20817
  have h_step_19817 : B.Finite := (hP.2.2.1 F E).2.1 auxDef_1317 h_step_28808
  have h_step_55141 : ∀ v ∈ B, below v ∈ auxDef_1317 := by
    intro v aux_sym_6589
    obtain ⟨w, hw, hvw⟩ := iff_of_place_lem_2.1 aux_sym_6589
    rwa [eq_of_place_lem_21 (hbelow v) hvw]
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.2 fun v h_step_3190 h_step_47838 => ?_
    obtain ⟨w, hw, hvw⟩ := iff_of_place_lem_2.1 h_step_3190
    have := h_step_55141 v h_step_47838
    rw [eq_of_place_lem_21 (hbelow v) hvw] at this
    exact this.1 hw
  have hK1 : ∀ (v : FinitePlace E) (a : F), v (algebraMap F E a) < 1 →
      v (algebraMap F E a) ≤ v (algebraMap F E (aux_sym_4795 (below v))) := by
    intro v a ha
    have h := aux_sym_10764 (below v) v (hbelow v) a
    have hwa : below v a < 1 :=
      lt_of_le_of_ne (h.1.1 ha.le) fun h1 => ha.ne (h.2.2 h1)
    exact alg_hom_le_of_place_lem hR (hbelow v) (h_step_31751 _ a hwa)
  have hK2 : ∀ (v : FinitePlace E) (x : E), x ≠ 0 → v x < 1 → ℓ v + log (v x) ≤ 0 := by
    intro v x hx hvx
    obtain ⟨ϖ, -, -, h_step_14030, h_step_33799⟩ := (hR E v).1
    have hpos : 0 < v x := FinitePlace.pos_iff.2 hx
    have := Real.log_le_log hpos (h_step_33799 x hvx)
    simp only [h_step_46911]
    linarith
  have h_step_16464 : ∀ v : FinitePlace E, 0 < v (algebraMap F E (aux_sym_4795 (below v))) :=
    fun v => FinitePlace.pos_iff.2 ((map_ne_zero _).2 (h_step_11958 _))
  have h_step_15622 : ∀ v : FinitePlace E, v (algebraMap F E (aux_sym_4795 (below v))) ≤ 1 :=
    fun v => (aux_sym_10764 (below v) v (hbelow v) _).1.2 (h_step_21518 _).le
  set u : FinitePlace E → ℝ := B.indicator fun v => -log (v (algebraMap F E (aux_sym_4795 (below v)))) with h_step_37092
  have hu0 : ∀ v, 0 ≤ u v := by
    intro v
    simp only [h_step_37092]
    refine Set.indicator_nonneg (fun v _ => ?_) v
    exact neg_nonneg.2 (Real.log_nonpos (apply_nonneg _ _) (h_step_15622 v))
  have h_step_15040 : (Function.support u).Finite := h_step_19817.subset (Set.support_indicator_subset)
  set c : FinitePlace E → ℝ := A.indicator ℓ + B.indicator ℓ - u with h_step_47321
  have h_step_54585 : ∀ v ∈ A, c v = ℓ v := by
    intro v aux_sym_6589
    have h_step_47838 : v ∉ B := Set.disjoint_left.1 hdisj aux_sym_6589
    simp [h_step_47321, h_step_37092, aux_sym_6589, h_step_47838]
  have h_step_30259 : ∀ v ∈ B, c v = ℓ v + log (v (algebraMap F E (aux_sym_4795 (below v)))) := by
    intro v aux_sym_6589
    have h_step_3190 : v ∉ A := Set.disjoint_right.1 hdisj aux_sym_6589
    simp [h_step_47321, h_step_37092, aux_sym_6589, h_step_3190]
  have h_step_29086 : ∀ v, v ∉ A → v ∉ B → c v = 0 := by
    intro v h_step_3190 h_step_47838
    simp [h_step_47321, h_step_37092, h_step_3190, h_step_47838]
  refine ⟨c, ?_, fun v => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (h_step_2914.union h_step_19817).subset fun v aux_sym_6589 => ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact aux_sym_6589 (h_step_29086 v h.1 h.2)
  · intro h
    refine h_step_54585 v ?_
    rcases h with h | h
    · exact aux_lem_2738 Set.subset_union_left h
    · refine iff_of_place_lem_2.2 ⟨below v, Or.inr ?_, hbelow v⟩
      intro h1
      exact h (by simpa using (aux_sym_10764 (below v) v (hbelow v) (N : F)).2.2 h1)
  · intro h_step_44515
    by_cases h_step_3190 : v ∈ A
    · rw [h_step_54585 v h_step_3190]; exact hℓ v
    by_cases h_step_47838 : v ∈ B
    · rw [h_step_30259 v h_step_47838]
      obtain ⟨ϖ, h_step_47700, h_step_44170, h_step_14030, -⟩ := (hR E v).1
      obtain ⟨b, hb⟩ := h_step_44515 ϖ (IntermediateField.subset_adjoin F _ (Set.mem_univ ϖ))
      have hbu := hK1 v b (by rw [← hb]; exact h_step_44170)
      have := Real.log_le_log (FinitePlace.pos_iff.2 h_step_47700) (hb.le.trans hbu)
      simp only [h_step_46911]
      linarith
    · rw [h_step_29086 v h_step_3190 h_step_47838]
  · rintro c' ⟨a, ha0, hva, hc'⟩
    have h_step_4997 : 0 < v (algebraMap F E a) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 ha0)
    by_cases h_step_3190 : v ∈ A
    · rw [h_step_54585 v h_step_3190]
      have := Real.log_nonpos h_step_4997.le hva.le
      simp only [h_step_46911]
      linarith
    by_cases h_step_47838 : v ∈ B
    · rw [h_step_30259 v h_step_47838]
      have := Real.log_le_log h_step_4997 (hK1 v a hva)
      simp only [h_step_46911]
      linarith
    · rw [h_step_29086 v h_step_3190 h_step_47838]
      have := hK2 v _ ((map_ne_zero _).2 ha0) hva
      simp only [h_step_46911] at this
      linarith
  · have h_step_6746 := h_step_49945 F E (aux_sym_8380 ∪ auxDef_1317) (h_step_20817.union h_step_28808) (by
      intro w hw
      by_contra h
      exact hw (Or.inr ⟨fun h' => hw (Or.inl h'), h⟩))
    rw [eq_of_place_lem_65] at h_step_6746
    have h_step_3668 : primeSum_2 (A ∪ B) = primeSum_2 A + primeSum_2 B := finsum_mem_union hdisj h_step_2914 h_step_19817
    have hpT : primeSum_2 (aux_sym_8380 ∪ auxDef_1317) = primeSum_2 aux_sym_8380 + primeSum_2 auxDef_1317 :=
      finsum_mem_union h_step_50356 h_step_20817 h_step_28808
    have h_step_50801 : primeSum_2 aux_sym_8380 ≤ primeSum_2 S + primeSum_2 aux_sym_7322 := by
      have h := finsum_mem_union_inter
        (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) hS h_step_33156
      have h0 := (hP.1 F (S ∩ aux_sym_7322) (S ∩ aux_sym_7322)).1
      simp only [primeSum_2] at h0 ⊢
      linarith
    have h_step_51502 := hA F E auxDef_1317 u h_step_28808 hu0 h_step_15040 fun w hw => ⟨aux_sym_4795 w, h_step_11958 w, h_step_21518 w, fun v aux_sym_6589 => by
      have h_step_47838 : v ∈ B := iff_of_place_lem_2.2 ⟨w, hw, aux_sym_6589⟩
      rw [eq_of_place_lem_21 aux_sym_6589 (hbelow v)]
      simp [h_step_37092, h_step_47838]⟩
    have hN' := place_finrank_le_lem_8 (F := F) (E := E) hA hN
    have h_step_47421 : ∑ᶠ v, A.indicator ℓ v = primeSum_2 A := (finsum_mem_def _ _).symm
    have h_step_21788 : ∑ᶠ v, B.indicator ℓ v = primeSum_2 B := (finsum_mem_def _ _).symm
    have hc : ∑ᶠ v, c v = primeSum_2 A + primeSum_2 B - ∑ᶠ v, u v := by
      simp only [h_step_47321, Pi.sub_apply, Pi.add_apply]
      rw [finsum_sub_distrib, finsum_add_distrib, h_step_47421, h_step_21788]
      · exact h_step_2914.subset (Set.support_indicator_subset)
      · exact h_step_19817.subset (Set.support_indicator_subset)
      · exact (h_step_2914.union h_step_19817).subset fun v aux_sym_6589 => by
          by_contra h
          simp only [Set.mem_union, not_or] at h
          simp [Set.indicator_of_notMem h.1, Set.indicator_of_notMem h.2] at aux_sym_6589
      · exact h_step_15040
    have hmul : (finrank F E : ℝ) * primeSum_2 aux_sym_8380 ≤ finrank F E * (primeSum_2 S + primeSum_2 aux_sym_7322) :=
      mul_le_mul_of_nonneg_left h_step_50801 (Nat.cast_nonneg _)
    rw [hc]
    rw [h_step_3668, hpT] at h_step_6746
    nlinarith

end aux_sym_5167.aux_sym_7962.Cone
