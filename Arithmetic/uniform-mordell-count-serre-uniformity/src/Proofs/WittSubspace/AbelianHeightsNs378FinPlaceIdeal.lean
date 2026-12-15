module
public import Proofs.AbelianHeights.AbelianHeightsNs378AbelianHeights306
import Proofs.WittSubspace.WittSubspaceNs936WittSubspaceNe

public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField IsDedekindDomain Module Real Height Function
open Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402 Corollaries.CoreArithmeticNs1128 Arithmetic2.V.EffectiveForm

variable {K : Type} [Field K] [NumberField K]

private lemma fin_place_ideal_val_iff_lem (w : FinitePlace K) (y : K) :
    w y = 1 ↔ (FinitePlace.maximalIdeal w).valuation K y = 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_eq_one, ← map_one (WithZeroMulInt.toNNReal _)]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).injective.eq_iff

omit [NumberField K] in
private lemma witt_subspace_eq_lem_936 {M : ℕ} (e : Fin M → K) (x : K) (a : Fin M) :
    matrixDetDef_4 (coreArithmeticDef_2142 e x) (fun _ _ ↦ 1) (fun _ : Unit ↦ .inr a) = abelianHeightsDef_388 e x a := by
  simp [matrixDetDef_4, Matrix.det_unique, coreArithmeticDef_2142, abelianHeightsDef_388]

private def IsPrimeSpectrumPropPred24 {M : ℕ} (e e' : Fin M → K) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  CoreArithmeticNs1506 e v ∧ CoreArithmeticNs1506 e' v ∧ (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)

private lemma fin_place_ideal_finite_lem {M : ℕ} {e e' : Fin M → K} (he : IsPrimeSpectrumInjNeZeroPred e)
    (matrix_linear_eq_zero_lem_1192 : IsPrimeSpectrumInjNeZeroPred e') {x : K} {w : FinitePlace K} {a : Fin M}
    (hz : ∀ j, abelianHeightsDef_186 e e' j ≠ 0 → w (abelianHeightsDef_186 e e' j) = 1) (hx : w (x - e a) ≠ 1) :
    IsPrimeSpectrumPropPred24 e e' x (FinitePlace.maximalIdeal w) := by
  set v := FinitePlace.maximalIdeal w
  have hunit : ∀ j, abelianHeightsDef_186 e e' j ≠ 0 → v.valuation K (abelianHeightsDef_186 e e' j) = 1 :=
    fun j hj ↦ (fin_place_ideal_val_iff_lem w _).mp (hz j hj)
  refine ⟨fun b ↦ ⟨hunit (.inl (.inl b)) (he.2 b), fun c hbc ↦
      hunit (.inr (.inl (b, c))) (sub_ne_zero.mpr (he.1.ne hbc))⟩,
    fun b ↦ ⟨hunit (.inl (.inr b)) (matrix_linear_eq_zero_lem_1192.2 b), fun c hbc ↦
      hunit (.inr (.inr (b, c))) (sub_ne_zero.mpr (matrix_linear_eq_zero_lem_1192.1.ne hbc))⟩, ?_⟩
  rcases lt_or_gt_of_ne (mt (fin_place_ideal_val_iff_lem w _).mpr hx) with h | h
  · exact .inr ⟨a, h⟩
  · refine .inl (lt_of_not_ge fun hx1 ↦ h.not_ge ?_)
    have h_dvd_hyp_70 : v.valuation K (e a) = 1 := hunit (.inl (.inl a)) (he.2 a)
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 h_dvd_hyp_70.le)

private lemma witt_subspace_exists_of_fin_place_ideal_lem_4 {M : ℕ} [NeZero M] {e e' : Fin M → K} {x : K}
    {w : FinitePlace K} (h : IsPrimeSpectrumPropPred24 e e' x (FinitePlace.maximalIdeal w)) :
    ∃ a, w (x - e a) ≠ 1 := by
  obtain ⟨hg, -, hp | ⟨a, ha⟩⟩ := h
  · refine ⟨0, fun h1 ↦ hp.ne' ?_⟩
    rw [fin_place_ideal_val_iff_lem, Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)] at h1
    exact h1
  · exact ⟨a, fun h1 ↦ ha.ne ((fin_place_ideal_val_iff_lem w _).mp h1)⟩

theorem witt_subspace_eq_lem_1908 : IsFinrankNePred := by
  intro M K _ _ e e' x E hM he matrix_linear_eq_zero_lem_1192 hx h_step_hyp_47216
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set u := abelianHeightsDef_388 e x with h_step_hyp_27284
  have hu : ∀ a, u a ≠ 0 := fun a ↦ inv_ne_zero (sub_ne_zero.mpr (hx a))
  choose a ha using fun w : InfinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  choose b hb using fun w : FinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  have hia : ∀ w : InfinitePlace K, ⨆ i, w (u i) = w (u (a w)) := fun w ↦
    le_antisymm (ciSup_le (ha w)) (Finite.le_ciSup_of_le (a w) le_rfl)
  have hib : ∀ w : FinitePlace K, ⨆ i, w (u i) = w (u (b w)) := fun w ↦
    le_antisymm (ciSup_le (hb w)) (Finite.le_ciSup_of_le (b w) le_rfl)
  set S := ⋃ i, mulSupport fun w : FinitePlace K ↦ w (x - e i)
  have hS : S.Finite :=
    Set.finite_iUnion fun i ↦ FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx i))
  set g := fun w : FinitePlace K ↦
    if IsPrimeSpectrumPropPred24 e e' x (FinitePlace.maximalIdeal w) then Arithmetic2.V.WittSubspaceNs1084.logNorm w else 0
  have hg : (support g).Finite := hS.subset fun w hw ↦ by
    by_cases h : IsPrimeSpectrumPropPred24 e e' x (FinitePlace.maximalIdeal w)
    · exact Set.mem_iUnion.mpr (witt_subspace_exists_of_fin_place_ideal_lem_4 h)
    · simp [g, h] at hw
  have h := h_step_hyp_47216 (fun w _ ↦ .inr (a w)) (fun w _ ↦ .inr (b w))
    (fun w ↦ by rw [witt_subspace_eq_lem_936]; exact hu _)
    (fun w ↦ by rw [witt_subspace_eq_lem_936]; exact hu _)
  simp only [witt_subspace_eq_lem_936, ← h_step_hyp_27284] at h
  obtain ⟨c, hcg, hc, h⟩ : ∃ c : FinitePlace K → ℝ, (∀ w, c w ≤ g w) ∧ (support c).Finite ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
        ∑ᶠ w : FinitePlace K, (log (w (u (b w))) - c w) ≤ E := by
    refine ⟨_, fun w ↦ ?_, ?_, h⟩
    · dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨hz, -, coeff_ne_zero_of_val_lem⟩ := h1
        exact absurd (fin_place_ideal_finite_lem he matrix_linear_eq_zero_lem_1192 hz coeff_ne_zero_of_val_lem) h2
      · exact log_natCast_nonneg _
      · exact le_rfl
    · refine hS.subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      split_ifs at hw with h1
      · obtain ⟨-, -, coeff_ne_zero_of_val_lem⟩ := h1
        exact Set.mem_iUnion.mpr ⟨b w, coeff_ne_zero_of_val_lem⟩
      · exact absurd rfl hw
  have hL : (support fun w : FinitePlace K ↦ log (w (u (b w)))).Finite :=
    Set.Finite.subset
      (WittSubspaceNs936.fin_place_finite_lem_2 (Function.ne_iff.mpr ⟨0, hu 0⟩))
      fun w hw h1 ↦ hw (by simp only [← hib, h1, log_one])
  have hH : logHeight u = ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
      ∑ᶠ w : FinitePlace K, log (w (u (b w))) := by
    have hinf : ∀ w : InfinitePlace K, 0 < (⨆ i, w (u i)) ^ w.mult := fun w ↦ by
      rw [hia]
      exact pow_pos (w.pos_iff.mpr (hu _)) _
    have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (u i) := fun w ↦ by
      rw [hib]
      exact FinitePlace.pos_iff.mpr (hu _)
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.mpr ⟨0, hu 0⟩),
      log_mul (Finset.prod_pos fun w _ ↦ hinf w).ne' (finprod_ne_zero fun w ↦ (hfin w).ne'),
      log_prod fun w _ ↦ (hinf w).ne', log_finprod hfin]
    simp [hia, hib, log_pow]
  have h_sum_hyp_258 : (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : CoreArithmeticNs1506 e v ∧ CoreArithmeticNs1506 e' v ∧
      (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ w, g w := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v ↦ ?_
    have core_arithmetic_eq_lem_15176 : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm v) = v :=
      FinitePlace.maximalIdeal_mk v
    rw [finsum_eq_if]
    simp only [g, IsPrimeSpectrumPropPred24, Arithmetic2.V.WittSubspaceNs1084.logNorm, core_arithmetic_eq_lem_15176]
  have hex : (finrank ℚ K : ℝ) * matrixLinearDef_792 e e' x = logHeight u - ∑ᶠ w, g w := by
    have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    simp only [matrixLinearDef_792, mass_2, logHeightFinrankDef, ← h_step_hyp_27284]
    rw [h_sum_hyp_258]
    field_simp
  rw [finsum_sub_distrib hL hc] at h
  have := finsum_le_finsum hc hg hcg
  rw [hex, hH]
  linarith

end Corollaries.AbelianHeightsNs378
