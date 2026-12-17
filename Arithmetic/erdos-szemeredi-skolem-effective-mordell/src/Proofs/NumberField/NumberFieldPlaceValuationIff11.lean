module
public import Proofs.NumberField.NumberFieldFinrankLog29
import Proofs.NumberField.NumberFieldPlaceValuationNe

public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField IsDedekindDomain Module Real Height Function
open AuxNs3019.AuxNs1254 AuxNs3019.AuxNs2440 AuxNs3019.aux_sym_2892 aux_sym_5167.V.aux_sym_7037

variable {K : Type} [Field K] [NumberField K]

private lemma aux_sym_5274 (w : FinitePlace K) (y : K) :
    w y = 1 ↔ (FinitePlace.maximalIdeal w).valuation K y = 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_eq_one, ← map_one (WithZeroMulInt.toNNReal _)]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).injective.eq_iff

omit [NumberField K] in
private lemma aux_sym_3020 {M : ℕ} (e : Fin M → K) (x : K) (a : Fin M) :
    matrixDetDef_2 (auxDef_10120 e x) (fun _ _ ↦ 1) (fun _ : Unit ↦ .inr a) = auxDef_5872 e x a := by
  simp [matrixDetDef_2, Matrix.det_unique, auxDef_10120, auxDef_5872]

private def auxDef_8136 {M : ℕ} (e e' : Fin M → K) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  AuxNs2605 e v ∧ AuxNs2605 e' v ∧ (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)

private lemma place_lem_7 {M : ℕ} {e e' : Fin M → K} (he : auxDef_10889 e)
    (aux_sym_7719 : auxDef_10889 e') {x : K} {w : FinitePlace K} {a : Fin M}
    (hz : ∀ j, auxDef_2665 e e' j ≠ 0 → w (auxDef_2665 e e' j) = 1) (hx : w (x - e a) ≠ 1) :
    auxDef_8136 e e' x (FinitePlace.maximalIdeal w) := by
  set v := FinitePlace.maximalIdeal w
  have hunit : ∀ j, auxDef_2665 e e' j ≠ 0 → v.valuation K (auxDef_2665 e e' j) = 1 :=
    fun j hj ↦ (aux_sym_5274 w _).mp (hz j hj)
  refine ⟨fun b ↦ ⟨hunit (.inl (.inl b)) (he.2 b), fun c hbc ↦
      hunit (.inr (.inl (b, c))) (sub_ne_zero.mpr (he.1.ne hbc))⟩,
    fun b ↦ ⟨hunit (.inl (.inr b)) (aux_sym_7719.2 b), fun c hbc ↦
      hunit (.inr (.inr (b, c))) (sub_ne_zero.mpr (aux_sym_7719.1.ne hbc))⟩, ?_⟩
  rcases lt_or_gt_of_ne (mt (aux_sym_5274 w _).mpr hx) with h | h
  · exact .inr ⟨a, h⟩
  · refine .inl (lt_of_not_ge fun hx1 ↦ h.not_ge ?_)
    have h_step_15935 : v.valuation K (e a) = 1 := hunit (.inl (.inl a)) (he.2 a)
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 h_step_15935.le)

private lemma ne_of_place_lem_4 {M : ℕ} [NeZero M] {e e' : Fin M → K} {x : K}
    {w : FinitePlace K} (h : auxDef_8136 e e' x (FinitePlace.maximalIdeal w)) :
    ∃ a, w (x - e a) ≠ 1 := by
  obtain ⟨hg, -, hp | ⟨a, ha⟩⟩ := h
  · refine ⟨0, fun h1 ↦ hp.ne' ?_⟩
    rw [aux_sym_5274, Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)] at h1
    exact h1
  · exact ⟨a, fun h1 ↦ ha.ne ((aux_sym_5274 w _).mp h1)⟩

theorem aux_lem_17803 : numberFieldFinrankDef_101 := by
  intro M K _ _ e e' x E hM he aux_sym_7719 hx h_step_41736
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set u := auxDef_5872 e x with h_step_24134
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
    if auxDef_8136 e e' x (FinitePlace.maximalIdeal w) then aux_sym_5167.V.AuxNs6103.aux_sym_4393 w else 0
  have hg : (support g).Finite := hS.subset fun w hw ↦ by
    by_cases h : auxDef_8136 e e' x (FinitePlace.maximalIdeal w)
    · exact Set.mem_iUnion.mpr (ne_of_place_lem_4 h)
    · simp [g, h] at hw
  have h := h_step_41736 (fun w _ ↦ .inr (a w)) (fun w _ ↦ .inr (b w))
    (fun w ↦ by rw [aux_sym_3020]; exact hu _)
    (fun w ↦ by rw [aux_sym_3020]; exact hu _)
  simp only [aux_sym_3020, ← h_step_24134] at h
  obtain ⟨c, hcg, hc, h⟩ : ∃ c : FinitePlace K → ℝ, (∀ w, c w ≤ g w) ∧ (support c).Finite ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
        ∑ᶠ w : FinitePlace K, (log (w (u (b w))) - c w) ≤ E := by
    refine ⟨_, fun w ↦ ?_, ?_, h⟩
    · dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨hz, -, aux_sym_8036⟩ := h1
        exact absurd (place_lem_7 he aux_sym_7719 hz aux_sym_8036) h2
      · exact log_natCast_nonneg _
      · exact le_rfl
    · refine hS.subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      split_ifs at hw with h1
      · obtain ⟨-, -, aux_sym_8036⟩ := h1
        exact Set.mem_iUnion.mpr ⟨b w, aux_sym_8036⟩
      · exact absurd rfl hw
  have hL : (support fun w : FinitePlace K ↦ log (w (u (b w)))).Finite :=
    Set.Finite.subset
      (NumberFieldPlaceNs28.aux_sym_9756 (Function.ne_iff.mpr ⟨0, hu 0⟩))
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
  have h_step_42243 : (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : AuxNs2605 e v ∧ AuxNs2605 e' v ∧
      (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ w, g w := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v ↦ ?_
    have aux_sym_6589 : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm v) = v :=
      FinitePlace.maximalIdeal_mk v
    rw [finsum_eq_if]
    simp only [g, auxDef_8136, aux_sym_5167.V.AuxNs6103.aux_sym_4393, aux_sym_6589]
  have hex : (finrank ℚ K : ℝ) * aux_sym_5624 e e' x = logHeight u - ∑ᶠ w, g w := by
    have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    simp only [aux_sym_5624, aux_sym_127, finrankDef_6, ← h_step_24134]
    rw [h_step_42243]
    field_simp
  rw [finsum_sub_distrib hL hc] at h
  have := finsum_le_finsum hc hg hcg
  rw [hex, hH]
  linarith

end AuxNs3019.AuxNs4487
