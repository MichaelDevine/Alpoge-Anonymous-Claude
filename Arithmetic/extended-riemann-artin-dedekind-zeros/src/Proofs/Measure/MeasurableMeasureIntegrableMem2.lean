module

public import Proofs.ZMod.ZmodNnreal12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs543

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem aux_mem_lem_2581 : ∀ᵐ μ ∂(measureEnnrealDef p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold measureEnnrealDef
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_of_measurable_lem_5 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * (aux_sym_9833.aux_sym_23 p g μ : ℝ)) (measureEnnrealDef p) := by
  obtain ⟨aux_sym_5171, hBf⟩ := hfB
  obtain ⟨aux_sym_3305, hBg⟩ := hgB
  have aux_sym_2417 : Measurable (aux_sym_9833.aux_sym_23 p f) := hf.indicator aux_sym_9833.Cone.measurable_lem_43
  have aux_sym_9945 : Measurable (aux_sym_9833.aux_sym_23 p g) := hg.indicator aux_sym_9833.Cone.measurable_lem_43
  refine Integrable.of_bound (aux_sym_2417.coe_nnreal_real.mul aux_sym_9945.coe_nnreal_real).aestronglyMeasurable
    ((aux_sym_5171 : ℝ) * aux_sym_3305) ?_
  filter_upwards [aux_mem_lem_2581 (p := p)] with μ hμ
  have h1 : aux_sym_9833.aux_sym_23 p f μ ≤ aux_sym_5171 := by
    unfold aux_sym_9833.aux_sym_23
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : aux_sym_9833.aux_sym_23 p g μ ≤ aux_sym_3305 := by
    unfold aux_sym_9833.aux_sym_23
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_lem_208 (r : ℕ) : ∑ i : Fin (r + 1), AuxNs829.aux_sym_7793 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [AuxNs829.aux_sym_7793, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem of_nnreal_lem_464 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : aux_sym_9833.AuxNs5949 n b) (hc : aux_sym_9833.AuxNs5949 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ aux_decl_165 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * primeSumDef p n (a • nnrealDef_146 r b c) ((3 * a) • nnrealDef_140 r a b c) - primeFinsetSumDef_8 p n ((3 * a) • nnrealDef_140 r a b c) =
      primeSumDef p n ((3 * a) • nnrealDef_140 r a b c) ((3 * a) • nnrealDef_140 r a b c) := by
  set K := a • nnrealDef_146 r b c with hK
  set aux_sym_7733 := (3 * a) • nnrealDef_140 r a b c with h_step_7753
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, -, -⟩ := hb
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * AuxNs829.aux_sym_7793 r i).toNNReal with ht
  have h_step_39945 : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have h_step_18424 : ∀ i j μ, aux_sym_7733 i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have aux_sym_1948 : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have aux_sym_9073 : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (h_step_39945 i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (aux_sym_4348 j)).add (aux_sym_7610 j))
  have aux_sym_10787 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_9057 + aux_sym_7990), fun μ _ => by
      rw [h_step_39945]
      gcongr
      · exact h_step_16121 j μ
      · exact hBc j μ⟩
  have h_step_45823 : ∀ i j, Measurable (aux_sym_7733 i j) := fun i j => by
    have e : aux_sym_7733 i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (h_step_18424 i j)
    rw [e]
    exact measurable_const.mul ((aux_sym_7610 j).add ((tm i).measurable.mul (aux_sym_4348 j)))
  have h_step_50166 : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, aux_sym_7733 i j μ ≤ B := fun i j => by
    obtain ⟨aux_sym_9070, hBt⟩ := aux_sym_1948 i
    exact ⟨3 * a * (aux_sym_7990 + aux_sym_9070 * aux_sym_9057), fun μ hμ => by
      rw [h_step_18424]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact h_step_16121 j μ⟩
  have aux_sym_10673 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_step_45774 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have h_step_36078 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_lem_5 (aux_sym_9073 i j) (h_step_45823 i j) (aux_sym_10787 i j) (h_step_50166 i j)
  have h_step_19045 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) *
      (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_lem_5 (h_step_45823 i j) aux_sym_10673 (h_step_50166 i j) h_step_45774
  have h_step_47991 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_lem_5 (h_step_45823 i j) (h_step_45823 i j) (h_step_50166 i j) (h_step_50166 i j)
  have aux_sym_2202 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ)) -
      2 * (AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ aux_decl_165 p
    swap
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hm]
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * AuxNs829.aux_sym_7793 r i)
        (fun i _ => by
          simp only [h_step_39945, h_step_18424, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, sum_lem_208, mul_zero]
    · obtain ⟨-, h_step_21050, h_step_34433⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans h_step_21050
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have aux_sym_8999 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_step_36804 : -((r : ℝ) / 2) ≤ AuxNs829.aux_sym_7793 r i := by simp only [AuxNs829.aux_sym_7793]; linarith
      have aux_sym_6142 : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have aux_sym_6640 : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * AuxNs829.aux_sym_7793 r i := by
        nlinarith [mul_nonneg aux_sym_6142 (show 0 ≤ AuxNs829.aux_sym_7793 r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 aux_sym_6640) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [h_step_39945, h_step_18424, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [AuxNs829.aux_sym_7793] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * primeSumDef p n K aux_sym_7733 - primeFinsetSumDef_8 p n aux_sym_7733 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ)) -
      2 * (AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂measureEnnrealDef p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ)) -
        2 * (AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), (3 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (K i j)) (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j)) -
          2 * (AuxNs829.aux_sym_7793 r i * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j)) (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((h_step_36078 i j).const_mul 3) (((h_step_19045 i j).const_mul (AuxNs829.aux_sym_7793 r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((h_step_36078 i j).const_mul 3).sub (((h_step_19045 i j).const_mul (AuxNs829.aux_sym_7793 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold primeSumDef primeFinsetSumDef_8 aux_sym_9833.Cone.aux_decl_156
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : primeSumDef p n aux_sym_7733 aux_sym_7733 = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) ∂measureEnnrealDef p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j) μ : ℝ) ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j)) (aux_sym_9833.aux_sym_23 p (aux_sym_7733 i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_step_47991 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => aux_sym_2202 j μ)

end aux_sym_10207.AuxNs214.AuxNs543
