module

public import Proofs.Measure.MeasurableMeasureFilter14
import Proofs.Measure.MeasurableMeasureIntegrable161

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B]

instance (j : B → ℕ) (κ : ℝ) : IsProbabilityMeasure (aux_sym_8265 j κ) := by unfold aux_sym_8265; infer_instance
theorem measurable_of_nnreal_lem_3 (s t : B → ℝ≥0) : Measurable (aux_sym_378 s t) := by
  unfold aux_sym_378; fun_prop
theorem measurable_lem_27 : Measurable (aux_sym_4028 : AuxNs34 B → B → ℝ) := by
  unfold aux_sym_4028; fun_prop
namespace aux_sym_5591
variable (P : aux_sym_5591)
theorem measurable_lem_72 : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := by
  unfold aux_sym_2331 aux_sym_4028; measurability
theorem measurable_lem_41 : MeasurableSet (P.aux_sym_2339 : Set (AuxNs34 B)) := by
  unfold aux_sym_2339 aux_sym_4028
  exact P.measurable_lem_72.inter
    (.union (by measurability) (measurableSet_le measurable_const (by fun_prop)))
theorem measurable_lem_81 : MeasurableSet (P.auxDef_3263 : Set (AuxNs34 B)) := by
  unfold auxDef_3263 aux_sym_4028; measurability
theorem measurable_lem_13 : MeasurableSet (P.aux_sym_7723 : Set (AuxNs34 B)) := by
  unfold aux_sym_7723 auxDef_3263 aux_sym_4028; measurability
theorem measurable_lem_156 : Measurable (P.y : AuxNs34 B → B → ℝ) := by
  unfold y; fun_prop
theorem measurable_lem_158 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.auxDef_858 G) :=
  P.measurable_lem_81.inter (h.preimage (f := fun ω : AuxNs34 B => fun β => (ω β).2) (by fun_prop))
theorem measurable_lem_144 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.auxDef_7819 G) :=
  P.measurable_lem_81.inter (h.preimage P.measurable_lem_156)

private theorem measure_ennreal_of_measurable_lem (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.auxDef_3263 ∩ {ω : AuxNs34 B | (fun β => g (ω β)) ∈ G}) =
      ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hF := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi _ _ fun _ : B => hg)
  refine Eq.trans ?_ ((hF.measure_preimage (((MeasurableSet.univ_pi fun _ : B =>
    measurableSet_Ico (a := P.A) (b := P.A + P.Δ)).prod h).nullMeasurableSet)).trans ?_)
  · congr 1
    ext ω
    exact ⟨fun h => ⟨fun i _ => h.1 i, h.2⟩, fun h => ⟨fun i => h.1 i trivial, h.2⟩⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp [ENNReal.ofReal_pow hΔ]

theorem measure_ennreal_eq_of_measurable_lem (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.auxDef_858 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.measure_ennreal_of_measurable_lem hΔ (g := fun u => u.2) (measurePreserving_add_prod (volume : Measure ℝ) volume) h
theorem measure_ennreal_eq_of_measurable_lem_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.auxDef_7819 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.measure_ennreal_of_measurable_lem hΔ (g := fun u => P.A + P.Δ - u.1) (((MeasurePreserving.id volume).prod
    (Measure.measurePreserving_sub_left volume _)).comp (Measure.measurePreserving_swap.comp
    (measurePreserving_prod_add (volume : Measure ℝ) volume))) h

private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ)
    (hAN : P.A * P.N = P.ε * κ) (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ)
    (hr : P.r = (MeasurableMeasureNs15.aux_decl_192 j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (AuxNs34 B)}
    (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (aux_sym_903 : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(aux_sym_8265 j κ).real S - P.r * volume.real G| ≤
      10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hsub : G ⊆ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (4 * P.N) := fun x hx =>
    Set.mem_univ_pi.2 fun β => hG x hx β
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top).ne
  have h_step_714 : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _)]
  have := MeasurableMeasureNs15.aux_le_lem_1186 j hκ hS hfin fun ω hω =>
    MeasurableMeasureNs15.card_le_lem_302 j hκ hε hε' hA hAN hN (aux_sym_903 ω hω)
  simpa only [h_step_714, hr, mul_assoc] using this
end aux_sym_5591

private theorem exp_le_lem_261 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have ht : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 4 * n)))).mul_const ((3 : ℝ) ^ b)
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (ht.eventually (eventually_le_nhds (by positivity))))).exists

private theorem aux_le_lem_1651 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c :=
  ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and
    ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually
      (eventually_le_nhds hc)))).exists

private theorem card_lem_143 (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (MeasurableMeasureNs15.aux_decl_192 j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B *
        σ ^ Fintype.card B =
      (MeasurableMeasureNs15.aux_decl_192 j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [MeasurableMeasureNs15.aux_decl_192, MeasurableMeasureNs15.aux_eq_lem_13318 _ hσ, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  field_simp
  ring

theorem aux_lem_31541 (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : aux_sym_5591, P.A = A * σ ∧ P.N = ε / A * σ ∧
      P.R = ρ * σ ∧
      P.ε = ε ∧ P.AuxNs149 j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (auxDef_11378 B P.N) := by
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β => by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := j) (Finset.mem_univ β)) 1⟩
  obtain ⟨A, hA1, h_step_17246, h_step_10671⟩ := exp_le_lem_261 (Fintype.card B) hn hε
  have hA : 0 < A := by linarith
  have aux_sym_3785 : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card B)) hε.le]
  set ν := ε / A
  have h_step_12390 : 0 < ν := by positivity
  have h_step_42684 : ν ≤ ε := div_le_self hε.le hA1
  have h_step_2766 : A * ν = ε := mul_div_cancel₀ ε hA.ne'
  have hd : ∀ κ : ℝ, 0 < κ → ∀ ω, 0 < MeasurableMeasureNs15.aux_decl_192 j κ ω := fun κ hκ ω =>
    Finset.prod_pos fun β _ => MeasurableMeasureNs15.aux_lt_lem_597 _ hκ _
  set c := (MeasurableMeasureNs15.aux_decl_192 j 1 fun _ => (A, 0)) * (ε * ν) ^ Fintype.card B
  have hc0 : 0 < c := mul_pos (hd 1 one_pos _) (by positivity)
  obtain ⟨ρ, hρ, h_step_31361, h_step_43467⟩ := aux_le_lem_1651 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (by positivity : 0 < ε ^ 2 * (c * (ε * ν) ^ Fintype.card B))
  have aux_sym_10642 : 0 < (ν / Fintype.card B) ^ Fintype.card B := by
    rcases (Fintype.card B).eq_zero_or_pos with h | h
    · simp [h]
    · exact pow_pos (div_pos h_step_12390 (Nat.cast_pos.2 h)) _
  refine ⟨A, ρ, c * (ν / Fintype.card B) ^ Fintype.card B, max 3 (8 / (ε ^ 2 * ν)), hA,
    mul_pos hc0 aux_sym_10642, fun σ hσ => ?_⟩
  have h_step_36236 : 3 ≤ σ := le_of_max_le_left hσ
  have h_step_16035 := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2 * ν)).1 (le_of_max_le_right hσ)
  have h_step_41279 : 0 < σ := by linarith
  have hκ : (0 : ℝ) < σ ^ 2 := by positivity
  have hn' := hn.ne'
  have hσ' := h_step_41279.ne'
  obtain ⟨r, hr⟩ : ∃ r, r = (MeasurableMeasureNs15.aux_decl_192 j (σ ^ 2) fun _ => (A * σ, 0)) *
      (ε * (ν * σ)) ^ Fintype.card B := ⟨_, rfl⟩
  have hrs : r * σ ^ Fintype.card B = c := by
    rw [hr, ← mul_assoc ε ν σ]; exact card_lem_143 j A (ε * ν) h_step_41279
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (hd _ hκ _) (by positivity)
  obtain ⟨P, h_step_13420, hPN, h_step_22529, hPR, hPε, h_step_50477, hPs⟩ : ∃ P : aux_sym_5591, P.A = A * σ ∧ P.N = ν * σ ∧
      P.Δ = ε * (ν * σ) ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.r = r ∧ P.s = A * σ / (2 * n) :=
    ⟨⟨_, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have aux_sym_6804 : 0 < P.N := by rw [hPN]; positivity
  have h_step_36501 : 0 ≤ P.Δ := by rw [h_step_22529]; positivity
  have h_step_41132 : P.Δ ≤ P.N := by rw [h_step_22529, hPN]; nlinarith [mul_pos h_step_12390 h_step_41279]
  have h_step_37854 : 0 < P.A := by rw [h_step_13420]; positivity
  have hAN : P.A * P.N = P.ε * σ ^ 2 := by rw [h_step_13420, hPN, hPε]; linear_combination σ ^ 2 * h_step_2766
  have hNN : P.N ^ 2 ≤ P.ε ^ 2 * σ ^ 2 := by rw [hPN, hPε, ← mul_pow]; gcongr
  have h_step_12771 : P.r = (MeasurableMeasureNs15.aux_decl_192 j (σ ^ 2) fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B := by
    rw [h_step_50477, h_step_13420, h_step_22529, hr]
  have aux_sym_903 : ∀ {G : Set (B → ℝ)}, (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
      (∀ ω ∈ P.auxDef_858 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) ∧
      ∀ ω ∈ P.auxDef_7819 G, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N := by
    intro G hG
    refine ⟨fun ω hω β => ?_, fun ω hω β => ?_⟩
    all_goals
      have h1 := hω.1 β
      have h2 := hG _ hω.2 β
      simp only [aux_sym_4028, aux_sym_5591.y] at h1 h2
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨P, h_step_13420, hPN, hPR, hPε, ⟨hPε ▸ hε, hPε ▸ hε', by rw [h_step_22529, hPε, hPN], ?_, h_step_37854,
    ?_, h_step_50477 ▸ hr0, fun G hG h_step_4260 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_step_37854.le h_step_36501 hAN hNN h_step_12771 h_step_4260
      (P.measurable_lem_158 hG) (P.measure_ennreal_eq_of_measurable_lem h_step_36501 hG) (aux_sym_903 h_step_4260).1,
    fun G hG h_step_4260 => P.flat j hκ (hPε ▸ hε) (hPε ▸ hε') h_step_37854.le h_step_36501 hAN hNN h_step_12771 h_step_4260
      (P.measurable_lem_144 hG) (P.measure_ennreal_eq_of_measurable_lem_2 h_step_36501 hG) (aux_sym_903 h_step_4260).2, ?_, by rw [hPs]; positivity,
    ?_, ?_⟩, ?_⟩
  · rw [hPε, h_step_22529]; linarith [show ε * (ε * (ν * σ)) = σ * (ε ^ 2 * ν) by ring]
  · rw [hPN, hPR, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_31361 h_step_41279.le
  · refine (MeasurableMeasureNs15.sum_le_lem_335 j hκ (by rw [hPR]; positivity)).trans ?_
    rw [hPR, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hσ'), hPε, h_step_50477, h_step_22529]
    convert h_step_43467 using 2
    rw [← hrs]; ring
  · intro β
    rw [hPs, h_step_13420, h_step_22529, hPN]
    have hq : 5 * σ ≤ A * σ / (4 * n) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [h_step_17246, h_step_41279]
    have h4 := div_le_div₀ (by positivity)
      (le_add_of_nonneg_right (a := A * σ) (by positivity : 0 ≤ ε * (ν * σ))) (by positivity)
      (hjn β)
    have : ν * σ ≤ σ := by nlinarith only [h_step_42684, aux_sym_3785, h_step_41279]
    linarith [show A * σ / (2 * n) = 2 * (A * σ / (4 * n)) by ring,
      show A * σ / n = 4 * (A * σ / (4 * n)) by ring]
  · rw [hPs, hPN, hPε, h_step_22529, show -(A * σ / (2 * n)) ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 by
      field_simp; ring]
    have := mul_le_mul_of_nonneg_right h_step_10671
      (pow_nonneg (by positivity : (0 : ℝ) ≤ ν * σ) (Fintype.card B))
    convert this using 1 <;> ring
  · rw [h_step_50477]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (measure_card_le_lem_4 aux_sym_6804) hr0.le)
    rw [hPN, ← hrs]; ring

end aux_sym_4249.AuxNs4096.AuxNs5507
