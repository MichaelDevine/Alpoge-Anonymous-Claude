module

public import Proofs.Metric.DistNnrealFinset5

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020 Finset

theorem integral_le_of_measure_ennreal_lem {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)

theorem aux_eq_lem_4956 (s : K) (ξ : aux_sym_6440 L.S) : (L.aux_sym_7362 s ξ).aux_sym_181 = ξ.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ ξ

theorem aux_lem_477 {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : aux_sym_6440 L.S, (∀ s, L.aux_sym_7362 s H = (aux_decl_235 hM hc U).aux_sym_347 (s, 1)) ∧ L.integralEnnrealNnrealDef H ≤ ENNReal.ofReal (aux_decl_235 hM hc U).aux_sym_92 ∧
      ∀ (ξ : aux_sym_6440 L.S) (R : ℝ), 0 ≤ R → aux_sym_740 ξ R → L.integralEnnrealNnrealDef ξ ≠ ∞ →
        ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (U v)) (L.aux_sym_7362 (c v) ξ) - (L.integralEnnrealNnrealDef ξ).toReal ≤ aux_sym_6129 ξ H := by
  obtain ⟨H, aux_sym_398, aux_sym_4448, aux_sym_8921⟩ := L.hn (detDef_13 c hc U)
  have ev : ∀ s, L.aux_sym_7362 s H = (aux_decl_235 hM hc U).aux_sym_347 (s, 1) := fun s => aux_sym_6440.ext (funext (aux_sym_398 s))
  refine ⟨H, ev, aux_sym_4448, fun ξ R hR hξ fin => ?_⟩
  have mean : H.aux_sym_181 = ∑ v, val (U v) := by rw [← aux_eq_lem_4956 L 0, ev, sum_eq_lem_582]
  have node : ∀ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (U v)) (L.aux_sym_7362 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((L.aux_sym_7362 (c v) ξ).step a)) (aux_sym_6440.aux_sym_294 (U v)) := fun v => by
    have := (L.aux_iff_lem_856 (c v)).2 hξ
    rw [aux_sym_876, aux_sym_6440.integral_eq_lem_85 hR this.1 this.2, aux_sym_6440.aux_eq_lem_8348]
  have aux_sym_2670 := fun v => aux_sym_6440.measure_lem_19 (L.aux_sym_7362 (c v) ξ) (aux_sym_6440.aux_sym_294 (U v)) (-R) R
  have h_step_46634 := aux_sym_6440.measure_lem_19 ξ H (-R) R
  have aux_sym_8160 : IntervalIntegrable (fun a => ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((L.aux_sym_7362 (c v) ξ).step a)) (aux_sym_6440.aux_sym_294 (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => aux_sym_2670 v).congr fun a _ => by simp
  have key := integral_le_of_measure_ennreal_lem (by linarith) (aux_sym_8160.sub h_step_46634) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := aux_sym_8921 U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [aux_sym_6440.aux_eq_lem_4130, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub aux_sym_8160 h_step_46634, intervalIntegral.integral_finsetSum fun v _ => aux_sym_2670 v] at key
  rw [aux_sym_6440.integral_eq_lem_85 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, AuxNs2646.integralEnnrealNnrealDef]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : aux_sym_6440 L.S}

def nnrealSumDef_19 (L : AuxNs2646 M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : aux_sym_6440 L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.aux_sym_181 + ϑ * (∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (L.aux_sym_7362 (ν (σ v)) ξ) - (L.integralEnnrealNnrealDef ξ).toReal)

theorem aux_eq_lem_12642 (aux_sym_4395 : 0 < ϑ) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) (ξ : aux_sym_6440 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, nnrealSumDef_19 L ν ϑ r z ξ σ) = L.auxDef_5392 ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (L.aux_sym_7362 (ν (σ v)) ξ)) =
      𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (L.aux_sym_7362 (ν i) ξ) := fun v =>
    aux_eq_lem_6060 (fun i => aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (L.aux_sym_7362 (ν i) ξ)) v
  have aux_sym_5647 : ∀ i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ) =
      -(r * ϑ) * ξ.aux_sym_181 + ϑ * ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (L.aux_sym_7362 (ν i) ξ) := fun i => by
    rw [sum_eq_lem_815 aux_sym_4395 (hz i), aux_eq_lem_4956]
    rfl
  simp only [nnrealSumDef_19, AuxNs2646.auxDef_5392, aux_sym_5647, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem aux_le_lem_10150 (hξ : aux_sym_740 ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : nnrealSumDef_19 L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have aux_sym_2804 := aux_le_lem_1753 L.fld_826 h₀ hξ
  have mean := (abs_le.1 ((aux_le_lem_5372 L.fld_826 ξ).trans aux_sym_2804)).1
  have aux_sym_10853 := sum_le_card_nsmul univ (fun v => aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (L.aux_sym_7362 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((aux_le_lem_2120 hm _ _).trans ((L.aux_eq_lem_11046 _ ξ).trans_le aux_sym_2804))
  rw [card_fin, nsmul_eq_mul] at aux_sym_10853
  push_cast at aux_sym_10853
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.integralEnnrealNnrealDef ξ).toReal_nonneg).trans aux_sym_10853) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [nnrealSumDef_19]
  linarith

theorem aux_lem_25589 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, aux_sym_740 (z i) (r * ϑ))
    (hξ : L.AuxNs83 ν ϑ z ξ) : aux_sym_740 ξ (r * ϑ) := by
  obtain ⟨aux_sym_444, h', range⟩ := L.aux_lem_249 hν (show (0 : ℝ) < ϑ from aux_sym_4395) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ aux_sym_444 ≤ 0 := by simpa using hξ.aux_sym_10973 h'
  rwa [dist_le_zero.1 this]

theorem dist_le_lem_329 (hξ : L.AuxNs83 ν ϑ z ξ) (range : aux_sym_740 ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : aux_sym_6440 L.S, (∀ s, L.aux_sym_7362 s Ξ = nnrealDef_183 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ aux_sym_5624 hM ν ϑ r z σ + aux_sym_2804 ξ ^ 2 - nnrealSumDef_19 L ν ϑ r z ξ σ := by
  obtain ⟨H, aux_sym_398, aux_sym_4448, aux_sym_8921⟩ := aux_lem_477 L h (aux_sym_5829 ϑ r z σ)
  have ev : ∀ s, L.aux_sym_7362 s ((ϑ • H).aux_sym_366 (-(r * ϑ))) = nnrealDef_183 hM ν ϑ r z σ s := fun s => by
    rw [L.aux_eq_lem_14614, L.eq_of_nnreal_lem_328, aux_sym_398, aux_eq_lem_10535 hM h]
  refine ⟨_, ev, ?_⟩
  have aux_sym_9834 : L.integralEnnrealNnrealDef H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top aux_sym_4448
  have h_step_127 : L.integralEnnrealNnrealDef ((ϑ • H).aux_sym_366 (-(r * ϑ))) = ϑ * L.integralEnnrealNnrealDef H := by rw [L.aux_eq_lem_5930, L.eq_of_nnreal_lem_61]
  have up := hξ.aux_le_lem_8812 (ζ := (ϑ • H).aux_sym_366 (-(r * ϑ))) (h_step_127 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top aux_sym_9834)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (aux_le_lem_5696 _) aux_sym_4448) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (aux_sym_8921 ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : aux_sym_6129 ((ϑ • H).aux_sym_366 (-(r * ϑ))) ξ = ϑ * aux_sym_6129 ξ H + -(r * ϑ) * ξ.aux_sym_181 := by
    rw [aux_sym_6440.aux_eq_lem_2540, aux_sym_1725, aux_sym_876]
  simp only [AuxNs2646.auxDef_5392, ev, h_step_127, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_lem, aux_sym_5624, ← ev 0, L.aux_eq_lem_11046, aux_eq_lem_8261 hM h, nnrealSumDef_19]
  linarith

theorem dist_le_lem_42 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ))
    (hξ : L.AuxNs83 ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (nnrealDef_183 hM ν ϑ r z σ s) (L.aux_sym_7362 s ξ) ^ 2 ≤ err σ := by
  have range := aux_lem_25589 aux_sym_4395 hν hπ (fun i => (hz i).2) hξ
  have aux_sym_3679 : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (nnrealDef_183 hM ν ϑ r z σ s) (L.aux_sym_7362 s ξ) ^ 2 ≤
      aux_sym_5624 hM ν ϑ r z σ + aux_sym_2804 ξ ^ 2 - nnrealSumDef_19 L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, h_step_53136⟩ := dist_le_lem_329 hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.dist_le_lem_216 s Ξ ξ) 2).trans h_step_53136
  refine ⟨fun σ => aux_sym_5624 hM ν ϑ r z σ + aux_sym_2804 ξ ^ 2 - nnrealSumDef_19 L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * aux_sym_8494 ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [aux_sym_8494, h] using (sq_nonneg _).trans (aux_sym_3679 σ h 0)
    · have := aux_le_lem_10150 (ν := ν) (z := z) range σ
      simp only [aux_sym_8494, h, ite_false, aux_eq_zero_lem_253 hM h]
      linarith [sq_nonneg (aux_sym_2804 ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, aux_eq_lem_12642 aux_sym_4395 hz,
      hξ.aux_eq_lem_5323]
    have h₁ := aux_le_lem_2326 hM aux_sym_4395 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (aux_le_lem_5409 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [aux_sym_8494, h] using aux_sym_3679 σ h s

end aux_sym_4249.aux_sym_1256.AuxNs6519
