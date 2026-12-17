module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasurableMeasureIntegrable96

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasurableMeasureNs110
open aux_sym_9833

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_decl_503 (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem le_of_nnreal_lem_33 {ε : ℝ≥0} (x : ℝ≥0) : aux_decl_503 ε x ≤ x := by
  unfold aux_decl_503
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem le_of_nnreal_lem_151 {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - aux_decl_503 ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < aux_decl_503 ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = aux_decl_503 ε x + ε := by unfold aux_decl_503; ring
  have : (x : ℝ) < (aux_decl_503 ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem mono_of_nnreal_lem (ε : ℝ≥0) : Monotone (aux_decl_503 ε) := fun x y h => by
  unfold aux_decl_503
  gcongr

theorem eq_zero_of_nnreal_lem_56 (ε : ℝ≥0) : aux_decl_503 ε 0 = 0 := by simp [aux_decl_503]

theorem measurable_of_nnreal_lem_8 {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => aux_decl_503 ε (f μ) := by
  unfold aux_decl_503
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def nnrealDef_151 (ε : ℝ≥0) (a : aux_sym_4209 L) : aux_sym_4209 L := fun τ k μ => aux_decl_503 ε (a τ k μ)

theorem of_nnreal_lem_392 {g : aux_sym_6503} {m : ℕ} {a : aux_sym_4209 L} (ε : ℝ≥0) (ha : aux_sym_4209.aux_sym_7508 g m a) : aux_sym_4209.aux_sym_7508 g m (nnrealDef_151 ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => measurable_of_nnreal_lem_8 (hm k) ε, ⟨B, fun k μ => (le_of_nnreal_lem_33 _).trans (hB k μ)⟩,
    fun k μ => mono_of_nnreal_lem ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (le_of_nnreal_lem_33 _).trans (h1 k μ)⟩
  · funext μ
    simp [nnrealDef_151, hz k hk, eq_zero_of_nnreal_lem_56]
  · simp only [nnrealDef_151]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [nnrealDef_151]
    rw [h0 k μ hμ, eq_zero_of_nnreal_lem_56]

theorem exp_mem_lem_20 {g : aux_sym_6503} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.fld_2681
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.fld_2271.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def aux_sym_283 (g : aux_sym_6503) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem aux_lem_10371 (g : aux_sym_6503) (i : ℕ) : aux_sym_283 g i ∈ g.aux_sym_2084 i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.fld_2271, le_rfl⟩
  nlinarith [g.fld_2681]

def aux_sym_293 (g : aux_sym_6503) (n N : ℕ) (ε : ℝ≥0) (a : aux_sym_4209 L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (aux_sym_283 g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem le_of_nnreal_lem_95 {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem eq_of_nnreal_lem_368 {g : aux_sym_6503} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : aux_sym_4209 L}
    (ha : aux_sym_4209.aux_sym_7508 g m a) (hb : aux_sym_4209.aux_sym_7508 g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : aux_sym_293 g n N ε a = aux_sym_293 g n N ε b) : nnrealDef_151 ε a = nnrealDef_151 ε b := by
  funext τ k μ
  simp only [nnrealDef_151]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      have hp := aux_lem_10371 g i
      rw [(ha τ).2.1.1 k i hi μ h_step_27829 _ hp, (hb τ).2.1.1 k i hi μ h_step_27829 _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [aux_sym_293] at hc
      rw [min_eq_right (le_of_nnreal_lem_95 hN ((ha τ).2.2 k _)),
        min_eq_right (le_of_nnreal_lem_95 hN ((hb τ).2.2 k _))] at hc
      simp only [aux_decl_503, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem alg_hom_card_le_of_nnreal_lem_3 {g : aux_sym_6503} {m : ℕ} {a : aux_sym_4209 L} (ha : aux_sym_4209.aux_sym_7508 g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    auxDef_1180 m a (nnrealDef_151 ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (nnrealDef_151 ε a τ k μ : ℝ) * nnrealDef_151 ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * nnrealDef_151 ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (exp_mem_lem_20 hi hmem))
    have aux_sym_5417 : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.fld_2271.ne', Real.log_exp]
    rw [← aux_sym_5417]
    refine MeasurableMeasureNs94.integral_log_le_of_measurable_lem_3 ((ha τ).1.1 k) (measurable_of_nnreal_lem_8 ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (le_of_nnreal_lem_33 _).trans ((ha τ).2.2 k μ)) g.fld_2271 ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (by have := g.fld_2681; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [nnrealDef_151, h0, eq_zero_of_nnreal_lem_56]
    · intro μ
      have h1 : ((aux_decl_503 ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast le_of_nnreal_lem_33 _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (aux_decl_503 ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact le_of_nnreal_lem_151 hε _
  unfold auxDef_1180 aux_sym_10827 integralNnrealFinsetDef
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end aux_sym_10207.AuxNs205.MeasurableMeasureNs110
