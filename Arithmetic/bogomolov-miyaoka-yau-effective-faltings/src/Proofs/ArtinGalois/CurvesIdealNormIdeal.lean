import Proofs.WittSubspace.CurvesInjAbsStruct6

noncomputable section

namespace Arithmetic2.MilnorWood.Curves

open NumberField Height Module Polynomial
open MatrixLinearNs110
open Arithmetic2.MilnorWood.MatrixLinearNs110

namespace ArtinGaloisNs474

open IsDedekindDomain

theorem ideal_norm_ideal_le_of_fin_place_lem_50 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K)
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

theorem ideal_eq_of_fin_place_lem_4 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (w : FinitePlace F) (v : FinitePlace E)
    (h : v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal) (x : F) :
    v (algebraMap F E x) = w x ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  have : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := ⟨h.symm⟩
  have := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal v.maximalIdeal x
  simpa [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal] using this

def finPlaceFinPlaceIdealDef {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (q : w.maximalIdeal.asIdeal.primesOver (𝓞 E)) : FinitePlace E :=
  FinitePlace.mk ⟨q.1, q.2.1, by
    have := q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q.1⟩

theorem core_arithmetic_iff_lem_680 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) :
    v ∈ InjSurjStruct E {w} ↔ v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal := by
  simp [InjSurjStruct]

open Classical in
theorem ideal_norm_ideal_le_of_fin_place_log_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (t : F) (matrix_linear_exists_lem_1318 : t ≠ 0) (h_step_hyp_57022 : w t < 1) (u : FinitePlace E → ℝ)
    (T : Finset (FinitePlace E)) (hT : ∀ v, u v ≠ 0 → v ∈ T)
    (hu : ∀ v ∈ InjSurjStruct E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) :
    (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ v ∈ T.filter (· ∈ InjSurjStruct E {w}), u v := by
  classical
  set p := w.maximalIdeal.asIdeal with hp
  set L := Real.log (Ideal.absNorm p) with hL
  have hN1 : (1 : ℝ) < Ideal.absNorm p := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h_lt_hyp_998 : 0 < L := Real.log_pos hN1
  have h_le_hyp_2570 : 0 < w t := FinitePlace.pos_iff.mpr matrix_linear_exists_lem_1318
  have hinv : (Ideal.absNorm p : ℝ) ≤ w t⁻¹ :=
    ideal_norm_ideal_le_of_fin_place_lem_50 w t⁻¹ (by rw [map_inv₀]; exact one_lt_inv₀ h_le_hyp_2570 |>.mpr h_step_hyp_57022)
  have h_log_hyp_156 : L ≤ -Real.log (w t) := by
    rw [← Real.log_inv, ← map_inv₀]
    exact Real.log_le_log (by linarith) hinv
  have hbound : ∀ v ∈ InjSurjStruct E {w}, ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L ≤ u v := by
    intro v core_arithmetic_eq_lem_15176
    refine le_trans ?_ (hu v core_arithmetic_eq_lem_15176)
    rw [ideal_eq_of_fin_place_lem_4 w v ((core_arithmetic_iff_lem_680 w v).mp core_arithmetic_eq_lem_15176) t, Real.log_pow]
    have : (0 : ℝ) ≤ ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos : ∀ v ∈ InjSurjStruct E {w}, 0 < v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) := by
    intro v core_arithmetic_eq_lem_15176
    have : v.maximalIdeal.asIdeal.LiesOver p := ⟨((core_arithmetic_iff_lem_680 w v).mp core_arithmetic_eq_lem_15176).symm⟩
    exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
      (v.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))
  have : Fintype (p.primesOver (𝓞 E)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at hsum
  have h_mem_hyp_4026 : ∀ v ∈ InjSurjStruct E {w}, v ∈ T := fun v core_arithmetic_eq_lem_15176 ↦ hT v (by
    have h1 := hbound v core_arithmetic_eq_lem_15176
    have h2 : (0 : ℝ) < ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by exact_mod_cast hpos v core_arithmetic_eq_lem_15176
    have := mul_pos h2 h_lt_hyp_998
    linarith)
  have artin_galois_eq_lem_782 : ∀ q : p.primesOver (𝓞 E), (finPlaceFinPlaceIdealDef w q).maximalIdeal.asIdeal = q.1 := by
    intro q
    simp [finPlaceFinPlaceIdealDef, FinitePlace.maximalIdeal_mk]
  have hcast : (finrank F E : ℝ) * L = ∑ q : p.primesOver (𝓞 E),
      ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
    rw [← Finset.sum_mul, ← hsum]
    push_cast
    rfl
  rw [hcast]
  calc ∑ q : p.primesOver (𝓞 E), ((q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L
      = ∑ v ∈ T.filter (· ∈ InjSurjStruct E {w}), ((v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) * L := by
        refine Finset.sum_bij (fun q _ ↦ finPlaceFinPlaceIdealDef w q) ?_ ?_ ?_ ?_
        · intro q _
          have core_arithmetic_eq_lem_15176 : finPlaceFinPlaceIdealDef w q ∈ InjSurjStruct E {w} := by
            rw [core_arithmetic_iff_lem_680, artin_galois_eq_lem_782]
            exact q.2.2.over.symm
          exact Finset.mem_filter.mpr ⟨h_mem_hyp_4026 _ core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176⟩
        · intro q₁ _ q₂ _ h
          apply Subtype.ext
          rw [← artin_galois_eq_lem_782 q₁, ← artin_galois_eq_lem_782 q₂, h]
        · intro v core_arithmetic_eq_lem_15176
          have hv' := (core_arithmetic_iff_lem_680 w v).mp (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
          refine ⟨⟨v.maximalIdeal.asIdeal, v.maximalIdeal.isPrime, ⟨hv'.symm⟩⟩,
            Finset.mem_univ _, ?_⟩
          simp only [finPlaceFinPlaceIdealDef]
          exact FinitePlace.mk_maximalIdeal v
        · intro q _
          rw [artin_galois_eq_lem_782]
    _ ≤ ∑ v ∈ T.filter (· ∈ InjSurjStruct E {w}), u v :=
        Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 ↦ hbound v (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2

end ArtinGaloisNs474

theorem ArtinGaloisNs474 : FinPlaceFinrankLogStruct6 := by
  intro F E _ _ _ _ _ S u hS hu0 hsupp ht
  classical
  set T := hsupp.toFinset with h_step_hyp_60652
  have hT : ∀ v, u v ≠ 0 → v ∈ T := fun v h ↦ hsupp.mem_toFinset.mpr h
  have hfin : ∑ᶠ v, u v = ∑ v ∈ T, u v :=
    finsum_eq_sum_of_support_subset u (by simp [h_step_hyp_60652])
  rw [hfin, primeSum, finsum_mem_eq_finite_toFinset_sum _ hS, Finset.mul_sum]
  calc ∑ w ∈ hS.toFinset, (finrank F E : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ hS.toFinset, ∑ v ∈ T.filter (· ∈ InjSurjStruct E {w}), u v := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨t, matrix_linear_exists_lem_1318, h_step_hyp_57022, htu⟩ := ht w (hS.mem_toFinset.mp hw)
        exact ArtinGaloisNs474.ideal_norm_ideal_le_of_fin_place_log_lem w t matrix_linear_exists_lem_1318 h_step_hyp_57022 u T hT htu
    _ = ∑ v ∈ hS.toFinset.biUnion (fun w ↦ T.filter (· ∈ InjSurjStruct E {w})), u v := by
        rw [Finset.sum_biUnion]
        intro w₁ _ w₂ _ coeff_ne_zero_of_val_lem
        simp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro v _ h₁ h₂
        apply coeff_ne_zero_of_val_lem
        rw [ArtinGaloisNs474.core_arithmetic_iff_lem_680] at h₁ h₂
        exact FinitePlace.maximalIdeal_injective
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective (h₁.symm.trans h₂))
    _ ≤ ∑ v ∈ T, u v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ ↦ hu0 v
        intro v core_arithmetic_eq_lem_15176
        obtain ⟨w, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_biUnion.mp core_arithmetic_eq_lem_15176
        exact (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).1

end Arithmetic2.MilnorWood.Curves
