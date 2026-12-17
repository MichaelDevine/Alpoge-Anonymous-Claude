import Proofs.NumberField.NumberFieldPlacePoly22

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs6255

open NumberField Height Module Polynomial
open aux_sym_279
open aux_sym_5167.aux_sym_7962.aux_sym_279

namespace AuxNs1220

open IsDedekindDomain

theorem ideal_le_of_place_lem_8 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
    (h : 1 < w x) : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  have hk := Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero _)
    (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))]
  apply zpow_le_zpow_right₀ (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm _).le)
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using hk

theorem place_alg_hom_eq_of_number_field_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def aux_sym_7663 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem aux_iff_lem_1343 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ aux_sym_325 E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [aux_sym_325]

open Classical in
theorem finrank_ideal_le_of_number_field_lem_9 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (aux_sym_9449 : t ≠ 0) (h_step_50472 : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ aux_sym_325 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ aux_sym_325 E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h_step_25146 : 0 < L := Real.log_pos hN1
  have h_step_9448 : 0 < w t := FinitePlace.pos_iff.mpr aux_sym_9449
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    ideal_le_of_place_lem_8 w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ h_step_9448 |>.mpr h_step_50472)
  have h_step_15171 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ aux_sym_325 E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v aux_sym_6589
    refine le_trans ?_ (hu v aux_sym_6589)
    rw [place_alg_hom_eq_of_number_field_lem w v ((aux_iff_lem_1343 w v).mp aux_sym_6589) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ aux_sym_325 E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v aux_sym_6589
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((aux_iff_lem_1343 w v).mp aux_sym_6589).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have h_step_51829 : ∀ v ∈ aux_sym_325 E {w}, v ∈ T := fun v aux_sym_6589 ↦ hT v (by
    have h1 := hbound v aux_sym_6589
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v aux_sym_6589
    have := mul_pos h2 h_step_25146
    linarith)
  have aux_sym_1068 : ∀ q : p.primesOver (𝓞 E), (aux_sym_7663 w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [aux_sym_7663, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ aux_sym_325 E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ aux_sym_7663 w q) ?_ ?_ ?_ ?_
        · intro q _
          have aux_sym_6589 : aux_sym_7663 w q ∈ aux_sym_325 E {w} := by
            rw [aux_iff_lem_1343, aux_sym_1068]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨h_step_51829 _ aux_sym_6589, aux_sym_6589⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← aux_sym_1068 q₁, ← aux_sym_1068 q₂, h]
        · intro v aux_sym_6589
          have hv' := (aux_iff_lem_1343 w v).mp (Finset.mem_filter.mp aux_sym_6589).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [aux_sym_7663]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [aux_sym_1068]
    _ ≤ ∑ v ∈ T.filter (· ∈ aux_sym_325 E {w}), u v :=
        Finset.sum_le_sum fun v aux_sym_6589 ↦ hbound v (Finset.mem_filter.mp aux_sym_6589).2

end AuxNs1220

theorem AuxNs1220 : numberFieldPlaceFinrankDef_71 := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with h_step_53689
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [h_step_53689])
  rw [hfin, primeSum_2, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ aux_sym_325 E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, aux_sym_9449, h_step_50472, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact AuxNs1220.finrank_ideal_le_of_number_field_lem_9 w t aux_sym_9449 h_step_50472 u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ aux_sym_325 E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ aux_sym_8036
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply aux_sym_8036
        rw [AuxNs1220.aux_iff_lem_1343] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v aux_sym_6589
        obtain ⟨w, -, aux_sym_6589⟩ := Finset.mem_biUnion.mp aux_sym_6589
        exact (Finset.mem_filter.mp aux_sym_6589).1

end aux_sym_5167.aux_sym_7962.AuxNs6255
