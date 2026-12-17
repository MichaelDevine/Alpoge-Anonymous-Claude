module
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasureZmodPrimeDefs22
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurablePrimeNnreal2
public import Proofs.Measure.MeasureIntegralLinIndepEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs4331

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

def nnrealDef_208 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def nnrealDef_60 (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : aux_decl_584 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem eq_of_nnreal_lem_187 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • nnrealDef_146 r b c = nnrealDef_208 r a b c + nnrealDef_60 r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, nnrealDef_146, nnrealDef_208, nnrealDef_60]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem aux_lem_15429 (L : NnrealStruct2 p n) : auxDef_3059 n (nnrealDef_208 r L.a L.b L.c) := by
  intro i
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, hba, hbz⟩ := L.fld_371
  obtain ⟨aux_sym_7610, ⟨aux_sym_7990, hBc⟩, hca, hcz⟩ := L.fld_1563
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * aux_sym_9057) + L.a * aux_sym_7990, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (aux_sym_4348 m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (aux_sym_7610 m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (h_step_16121 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have aux_sym_989 := hbz m (L.fld_2396.trans hm)
    have hc0 := hcz m (L.fld_2396.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [nnrealDef_208, aux_sym_989, hc0, hz]

theorem aux_lem_18363 (L : NnrealStruct2 p n) : auxDef_3059 n (nnrealDef_60 r L.a L.b) := by
  intro i
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, hba, hbz⟩ := L.fld_371
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * aux_sym_9057), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (aux_sym_4348 m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (h_step_16121 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have aux_sym_989 := hbz m (L.fld_2396.trans hm)
    funext μ
    simp [nnrealDef_60, aux_sym_989]

theorem aux_lem_23020 (L : NnrealStruct2 p n) : AuxNs3837 p (nnrealDef_208 r L.a L.b L.c) := by
  intro i j μ _
  simp only [nnrealDef_208]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem aux_lem_5111 (L : NnrealStruct2 p n) : AuxNs3837 p (nnrealDef_60 r L.a L.b) := by
  intro i j μ _
  simp only [nnrealDef_60]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem aux_le_lem_2405 (L : NnrealStruct2 p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    nnrealDef_208 r L.a L.b L.c i.castSucc l μ ≤ nnrealDef_208 r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [nnrealDef_208]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem aux_mem_lem_772 : ∀ᵐ μ ∂(measureEnnrealDef p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold measureEnnrealDef
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_of_measurable_nnreal_lem_5 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * (aux_sym_9833.aux_sym_23 p g μ : ℝ)) (measureEnnrealDef p) := by
  obtain ⟨aux_sym_5171, hBf⟩ := hfB
  obtain ⟨aux_sym_3305, hBg⟩ := hgB
  have aux_sym_2417 : Measurable (aux_sym_9833.aux_sym_23 p f) := hf.indicator aux_sym_9833.Cone.measurable_lem_43
  have aux_sym_9945 : Measurable (aux_sym_9833.aux_sym_23 p g) := hg.indicator aux_sym_9833.Cone.measurable_lem_43
  refine Integrable.of_bound (aux_sym_2417.coe_nnreal_real.mul aux_sym_9945.coe_nnreal_real).aestronglyMeasurable
    ((aux_sym_5171 : ℝ) * aux_sym_3305) ?_
  filter_upwards [aux_mem_lem_772 (p := p)] with μ hμ
  have h1 : aux_sym_9833.aux_sym_23 p f μ ≤ aux_sym_5171 := by
    unfold aux_sym_9833.aux_sym_23
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : aux_sym_9833.aux_sym_23 p g μ ≤ aux_sym_3305 := by
    unfold aux_sym_9833.aux_sym_23
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_eq_zero_lem_46 (r : ℕ) : ∑ i : Fin (r + 1), aux_sym_10207.AuxNs829.aux_sym_7793 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [aux_sym_10207.AuxNs829.aux_sym_7793, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem aux_eq_lem_1278 (i : Fin (r + 1)) : aux_sym_10207.AuxNs829.aux_sym_7793 r (Fin.rev i) = -aux_sym_10207.AuxNs829.aux_sym_7793 r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [aux_sym_10207.AuxNs829.aux_sym_7793, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem aux_lem_32282 (L : NnrealStruct2 p n) :
    3 * (primeSumDef p n (nnrealDef_208 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) +
      primeDef_70 p n (nnrealDef_60 r L.a L.b) (nnrealIndicatorDef_4 r L.a L.b L.c)) - primeFinsetSumDef_8 p n (nnrealIndicatorDef_4 r L.a L.b L.c) =
      primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) := by
  have h_step_39829 : auxDef_3059 n (nnrealDef_208 r L.a L.b L.c) := aux_lem_15429 L
  have h_step_10031 : auxDef_3059 n (nnrealDef_60 r L.a L.b) := aux_lem_18363 L
  have h_step_12115 : auxDef_3059 n (nnrealIndicatorDef_4 r L.a L.b L.c) := AuxNs3473.aux_lem_18757 L
  set Y := nnrealDef_208 r L.a L.b L.c with hY
  set X := nnrealDef_60 r L.a L.b with hX
  set K := nnrealIndicatorDef_4 r L.a L.b L.c with hK
  have aux_sym_4440 : ∀ {T : aux_decl_584 r}, auxDef_3059 n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have h_step_14124 : ∀ {T : aux_decl_584 r}, auxDef_3059 n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have aux_sym_10673 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_step_45774 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have aux_sym_8671 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (Y i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_nnreal_lem_5 (h_step_14124 h_step_39829 i j) (h_step_14124 h_step_12115 i j) (aux_sym_4440 h_step_39829 i j) (aux_sym_4440 h_step_12115 i j)
  have aux_sym_10340 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (X i j) μ : ℝ) *
      (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_nnreal_lem_5 (h_step_14124 h_step_10031 i j) (h_step_14124 h_step_12115 _ j) (aux_sym_4440 h_step_10031 i j) (aux_sym_4440 h_step_12115 _ j)
  have aux_sym_7506 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) *
      (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_nnreal_lem_5 (h_step_14124 h_step_12115 i j) aux_sym_10673 (aux_sym_4440 h_step_12115 i j) h_step_45774
  have h_step_16371 : ∀ i j, Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_nnreal_lem_5 (h_step_14124 h_step_12115 i j) (h_step_14124 h_step_12115 i j) (aux_sym_4440 h_step_12115 i j) (aux_sym_4440 h_step_12115 i j)
  have aux_sym_2202 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((aux_sym_9833.aux_sym_23 p (Y i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) +
      3 * ((aux_sym_9833.aux_sym_23 p (X i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (aux_sym_10207.AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ aux_decl_165 p
    swap
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hm]
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ auxDef_1974 (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, nnrealIndicatorDef_4]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have h_step_21050 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have aux_sym_9176 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, h_step_23904⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = aux_sym_8122 (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, h_step_23904]; rfl
    have h_step_54988 : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [h_step_23904, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have h_step_2978 : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [h_step_23904]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ aux_sym_10207.AuxNs829.aux_sym_7793 r i ∧ aux_sym_10207.AuxNs829.aux_sym_7793 r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have aux_sym_8999 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [aux_sym_10207.AuxNs829.aux_sym_7793]
      constructor <;> linarith
    have h_step_15930 : ∀ i, (K i j μ : ℝ) = A + g * aux_sym_10207.AuxNs829.aux_sym_7793 r i := fun i => by
      have e : K i j μ = (A + g * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, nnrealIndicatorDef_4]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_2978) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ aux_sym_10207.AuxNs829.aux_sym_7793 r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le aux_sym_9176]
    have h_step_4577 : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + aux_sym_10207.AuxNs829.aux_sym_7793 r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, nnrealDef_208, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← h_step_23904, aux_sym_10207.AuxNs829.aux_sym_7793]
        ring
    have h_step_12402 : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + aux_sym_10207.AuxNs829.aux_sym_7793 r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, nnrealDef_60, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, aux_sym_10207.AuxNs829.aux_sym_7793]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * aux_sym_10207.AuxNs829.aux_sym_7793 r i) (fun i _ => by
        rw [h_step_4577 i, h_step_12402 i, h_step_15930 i, h_step_15930 (Fin.rev i), aux_eq_lem_1278, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * aux_sym_10207.AuxNs829.aux_sym_7793 r i ^ 2) * h_step_54988 +
          aux_sym_10207.AuxNs829.aux_sym_7793 r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, sum_eq_zero_lem_46, mul_zero]
  have hL : 3 * (primeSumDef p n Y K + primeDef_70 p n X K) - primeFinsetSumDef_8 p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((aux_sym_9833.aux_sym_23 p (Y i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) +
      3 * ((aux_sym_9833.aux_sym_23 p (X i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (aux_sym_10207.AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂measureEnnrealDef p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((aux_sym_9833.aux_sym_23 p (Y i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) +
        3 * ((aux_sym_9833.aux_sym_23 p (X i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (aux_sym_10207.AuxNs829.aux_sym_7793 r i * ((aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), (3 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (Y i j)) (aux_sym_9833.aux_sym_23 p (K i j)) +
          3 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (X i j)) (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j)) -
          2 * (aux_sym_10207.AuxNs829.aux_sym_7793 r i * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (K i j)) (aux_sym_9833.aux_sym_23 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((aux_sym_9833.aux_sym_23 p (Y i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ)) +
          3 * ((aux_sym_9833.aux_sym_23 p (X i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K (Fin.rev i) j) μ : ℝ))) (measureEnnrealDef p) :=
        fun i => ((aux_sym_8671 i j).const_mul 3).add ((aux_sym_10340 i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((aux_sym_7506 i j).const_mul (aux_sym_10207.AuxNs829.aux_sym_7793 r i)).const_mul 2),
          integral_add ((aux_sym_8671 i j).const_mul 3) ((aux_sym_10340 i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((aux_sym_7506 i j).const_mul (aux_sym_10207.AuxNs829.aux_sym_7793 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold primeDef_70 primeSumDef primeFinsetSumDef_8 aux_sym_9833.Cone.aux_decl_156
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : primeSumDef p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) ∂measureEnnrealDef p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (K i j) μ : ℝ) ∂measureEnnrealDef p =
        ∑ i : Fin (r + 1), integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (K i j)) (aux_sym_9833.aux_sym_23 p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_step_16371 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => aux_sym_2202 j μ)
private theorem aux_lem_31522 {Γ : Type} (Y : aux_sym_1797 → Γ) : aux_sym_34 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]

theorem le_of_zmod_finset_lem_8 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Δ : Type} {Z' : aux_sym_1797 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (aux_sym_5944 : AuxNs2909 Z) (h_step_29191 : Indep Z Z') (s : AuxNs269) :
    aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) ^ 2 ≤
      aux_sym_6129 (zmodFinsetDef_15 S L r N ℓ y Z s) (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) := by
  classical
  have h_step_39829 : auxDef_3059 n (nnrealDef_208 r L.a L.b L.c) := aux_lem_15429 L
  have h_step_10031 : auxDef_3059 n (nnrealDef_60 r L.a L.b) := aux_lem_18363 L
  have h_step_12115 : auxDef_3059 n (nnrealIndicatorDef_4 r L.a L.b L.c) := AuxNs3473.aux_lem_18757 L
  have h_step_15994 : auxDef_13596 p (nnrealIndicatorDef_4 r L.a L.b L.c) := AuxNs3473.aux_lem_22884 L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, AuxNs3134 (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with aux_sym_6589
    · exact (hy v aux_sym_6589).aux_lem_32935 h_step_29191.2.1
    · exact ⟨∅, aux_lem_31522 _⟩
  have key := aux_sym_10207.AuxNs829.sum_le_of_zmod_finset_lem_11 S hW hn aux_sym_5944 h_step_12115 h_step_15994 N (fun _ => nnrealDef_208 r L.a L.b L.c)
    (fun _ => nnrealDef_60 r L.a L.b) (fun _ => h_step_39829) (fun _ => h_step_10031) (fun _ => aux_lem_5111 L)
    (fun _ i l μ _ _ => aux_le_lem_2405 L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => aux_lem_23020 L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have aux_sym_9320 : aux_sym_312 p N (fun v => zmodDef_159 S n (nnrealDef_208 r L.a L.b L.c) Z (ℓ v) ⊞₂ zmodDef_159 S n (nnrealDef_60 r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.aux_sym_205 p) = zmodFinsetDef_15 S L r N ℓ y Z s := by
    unfold zmodFinsetDef_15
    apply AuxNs5099.aux_eq_lem_16612
    intro v aux_sym_6589
    rw [eq_of_nnreal_lem_187, aux_eq_lem_12746 S h_step_39829 h_step_10031 aux_sym_5944]
    simp only [hud, if_pos aux_sym_6589]
  have hn2 : aux_sym_2804 (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) ^ 2 = primeSumDef p n (nnrealIndicatorDef_4 r L.a L.b L.c) (nnrealIndicatorDef_4 r L.a L.b L.c) := by
    rw [← aux_sym_10207.AuxNs829.aux_eq_lem_2989 S h_step_12115 h_step_12115 aux_sym_5944 s]
    unfold aux_sym_6129
    rw [dist_self]
    ring
  rw [hn2, ← aux_lem_32282 L, ← aux_sym_9320]
  exact key

end aux_sym_10207.AuxNs4689.AuxNs4331
