module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureIntegralGalois2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs3052.MeasurableMeasureNs37
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

theorem measurable_lem_23 (P : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (aux_sym_2427.aux_sym_3831 P h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem aux_le_lem_7726 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

theorem aux_le_lem_7013 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η (j + 1) μ ≤ aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> first | omega | simp

theorem aux_eq_zero_lem_680 (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ = 0 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem sum_eq_lem_41 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    nnrealSumDef_2 (n := n) f h η t j μ = ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f t k - k') h η j μ := by
  simp [nnrealSumDef_2, Finset.sum_apply]

theorem aux_le_lem_2012 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    nnrealSumDef_2 (n := n) f h η t j μ ≤ n := by
  rw [sum_eq_lem_41]
  calc ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f t k - k') h η j μ
      ≤ ∑ h_step_42205 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => aux_le_lem_7726 _ _ _ _ _
    _ = n := by simp

theorem aux_le_lem_6458 {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (h_step_3053 : auxDef_10122 β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (aux_sym_8036 : aux_sym_9270 f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold aux_sym_9270 aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583 at aux_sym_8036
  split_ifs at aux_sym_8036 with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (h_step_3053.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have aux_sym_10106 : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at aux_sym_10106
    linarith
  · simp at aux_sym_8036
  · simp at aux_sym_8036

theorem aux_le_lem_5039 (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (h_step_27654 : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have aux_sym_8999 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold aux_sym_10207.AuxNs829.aux_sym_7793
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 aux_sym_8999),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem aux_le_lem_4783 {ω : AuxNs26} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : aux_sym_9833.auxDef_5356)
    (hw : AuxNs6111 ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    AuxNs5949 n (auxDef_8707 (n := k) f h η r h β i) ∧ ∀ m μ, (auxDef_8707 (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, aux_sym_11025, h_step_3053, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, aux_sym_9270 f h η β j μ ≤ 1 := fun j μ => aux_le_lem_7726 _ _ _ _ _
  have hbound : ∀ m μ, auxDef_8707 (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold auxDef_8707 nnrealDef_140
    have hc := aux_le_lem_2012 (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal * aux_sym_9270 f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : aux_sym_9270 f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, h_step_27654⟩ := aux_le_lem_6458 hh hη β (h_step_3053 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (aux_le_lem_5039 r i hh hμ h_step_27654) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold auxDef_8707 nnrealDef_140
    have aux_sym_7610 : Measurable (nnrealSumDef_2 (n := k) f h η β.1 m) := by
      have : nnrealSumDef_2 (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact sum_eq_lem_41 _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurable_lem_23 _ _ _ _
    have aux_sym_4348 : Measurable (aux_sym_9270 f h η β m) := measurable_lem_23 _ _ _ _
    have aux_sym_8282 : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * aux_sym_10207.AuxNs829.aux_sym_7793 r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact aux_sym_7610.add (aux_sym_8282.mul aux_sym_4348)
  · unfold auxDef_8707 nnrealDef_140
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (aux_le_lem_7013 _ _ _ _ _) (zero_le))
    rw [sum_eq_lem_41, sum_eq_lem_41]
    exact Finset.sum_le_sum fun _ _ => aux_le_lem_7013 _ _ _ _ _
  · funext μ
    unfold auxDef_8707 nnrealDef_140
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((h_step_3053 β.1).1 t) (le_trans aux_sym_11025 hm))
    have aux_sym_989 : aux_sym_9270 f h η β m μ = 0 := aux_eq_zero_lem_680 _ _ _ (hz _) _
    have hc0 : nnrealSumDef_2 (n := k) f h η β.1 m μ = 0 := by
      rw [sum_eq_lem_41]
      exact Finset.sum_eq_zero fun c _ => aux_eq_zero_lem_680 _ _ _ (hz c) _
    simp [aux_sym_989, hc0]
  · have := hbound m μ
    have h' : (auxDef_8707 (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem le_of_nnreal_lem_142 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    AuxNs5949 n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, aux_sym_6647⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, aux_sym_6647 m hm']

end aux_sym_10207.AuxNs214.AuxNs3052.MeasurableMeasureNs37
