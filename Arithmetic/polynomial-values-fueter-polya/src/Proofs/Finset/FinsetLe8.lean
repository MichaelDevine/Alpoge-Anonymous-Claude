module
public import Proofs.MvPolynomial.MvpolyMatrixFinset10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855

theorem aux_le_lem_10216 {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem aux_eq_lem_3739 (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    sumDef_162 (auxDef_7760 r + γ) u v = u ^ 3 * v - r * v ^ 3 + sumDef_162 γ u v := by
  rw [aux_eq_lem_13903, aux_eq_lem_10991]

theorem aux_lem_5455 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) (u v b : ℝ) :
    sumDef_162 γ u (v + b) =
      sumDef_162 γ u v + auxDef_8631 γ 0 1 u v * b + auxDef_8631 γ 0 2 u v * b ^ 2 := by
  have h_step_12017 : auxDef_8631 γ 0 3 u v = 0 := aux_eq_zero_lem_2053 hγ (by norm_num) u v
  have h := sum_mem_lem_5 γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, h_step_12017, aux_eq_lem_9504]

theorem aux_le_lem_10324 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → AuxNs6425 e s u₀ v₀ →
      AuxNs6425 e s u₁ v₁ → |sumDef_162 (auxDef_7760 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_162 (auxDef_7760 r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := aux_le_lem_368 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : aux_sym_5568 (auxDef_7760 r + γ) 54 := (aux_lem_25810 r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ auxDef_8181 γ := by
    unfold auxDef_8181
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * auxDef_8181 (auxDef_7760 r + γ) * K ^ 7 := ⟨_, rfl⟩
  have aux_sym_9176 : 0 ≤ C := by
    have : 0 ≤ auxDef_8181 (auxDef_7760 r + γ) := by
      unfold auxDef_8181
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + auxDef_8181 γ * K ^ 7 + auxDef_8181 γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have h_step_9279 : 0 < e ^ 3 / 2 := by positivity
  have aux_sym_7333 : 0 ≤ M := by rw [hM]; positivity
  have h_step_14710 : M * (e ^ 3 / 2) =
      2 * |K₁| + auxDef_8181 γ * K ^ 7 + auxDef_8181 γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ h_step_265 hH₁ aux_sym_4153 ha
  obtain ⟨hs1, h_step_52984⟩ := aux_le_lem_10216 aux_sym_7333 hs
  obtain ⟨h_step_22970, hv₀⟩ := AuxNs6425.aux_lem_262 he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := AuxNs6425.aux_lem_262 he hs1 hb₁
  rw [← hK] at h_step_22970 hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ h_step_265
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨h_step_5982, -, h_step_31353, -⟩ := id hb₀
  obtain ⟨-, -, h_step_55505, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have h_step_5844 : 0 < v₀ := lt_of_lt_of_le (by positivity) h_step_31353
  have h_step_13242 : 0 < v₁ := lt_of_lt_of_le (by positivity) h_step_55505
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      auxDef_8631 γ 0 1 u₁ v₀ + auxDef_8631 γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have aux_sym_5024 : sumDef_162 (auxDef_7760 r + γ) u₁ v₁ - sumDef_162 (auxDef_7760 r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := aux_lem_5455 hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [aux_eq_lem_3739, aux_eq_lem_3739, h, hQ]
    ring
  have h_step_8913 : |auxDef_8631 γ 0 1 u₁ v₀| ≤ auxDef_8181 γ * K ^ 7 * s ^ 30 := by
    simpa using aux_le_lem_4590 hγ 0 1 hK1 hs1 hu₁ hv₀
  have h_step_4774 : |auxDef_8631 γ 0 2 u₁ v₀| ≤ auxDef_8181 γ * K ^ 7 * s ^ 12 := by
    simpa using aux_le_lem_4590 hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have aux_sym_8200 : auxDef_8631 γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      auxDef_8181 γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |auxDef_8631 γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |auxDef_8631 γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul h_step_4774 hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 h_step_5982 3
  have h_step_51869 : 0 ≤ r * (v₁ * v₀) := by positivity
  have h_step_16030 : (2 * |K₁| + auxDef_8181 γ * K ^ 7 + auxDef_8181 γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← h_step_14710]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have h_step_9169 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h_step_12739 : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (auxDef_8631 γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have h_step_27557 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := aux_le_lem_7331 (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    h_step_22970 hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, aux_eq_lem_9279] at hT
  have hT' : |sumDef_162 (auxDef_7760 r + γ) u₁ v₀ - sumDef_162 (auxDef_7760 r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have h_step_19903 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) aux_sym_4153
  have h_step_53993 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← aux_sym_5024, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp h_step_265
      have aux_sym_5665 := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, aux_sym_5665.1, aux_sym_5665.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left h_step_27557 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at h_step_53993
    refine h_step_53993.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem aux_le_lem_642 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → AuxNs6425 e s u v →
      |sumDef_162 (auxDef_7760 r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |auxDef_8631 (auxDef_7760 r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := aux_le_lem_368 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ auxDef_8181 γ := by
    unfold auxDef_8181
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + auxDef_8181 γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have aux_sym_8919 : 0 < r * e ^ 2 := by positivity
  have aux_sym_7333 : 0 ≤ M := by rw [hM]; positivity
  have h_step_34928 : M * (r * e ^ 2) = |K₁| + auxDef_8181 γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs aux_sym_903 aux_sym_1515 => ?_⟩
  obtain ⟨hs1, h_step_52984⟩ := aux_le_lem_10216 aux_sym_7333 hs
  obtain ⟨hu, aux_sym_6589⟩ := AuxNs6425.aux_lem_262 he hs1 aux_sym_903
  rw [← hK] at hu aux_sym_6589
  have hφ := hK₁ s u v hs1 aux_sym_903 aux_sym_1515
  obtain ⟨-, -, aux_sym_10642, -⟩ := id aux_sym_903
  have htc : |auxDef_8631 γ 0 1 u v| ≤ auxDef_8181 γ * K ^ 7 * s ^ 30 := by
    simpa using aux_le_lem_4590 hγ 0 1 hK1 hs1 hu aux_sym_6589
  have aux_sym_3543 : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 aux_sym_10642 2
  have h_step_2030 : (|K₁| + auxDef_8181 γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← h_step_34928]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have h_step_9169 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left aux_sym_3543 hr.le
  have heq : auxDef_8631 (auxDef_7760 r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + auxDef_8631 γ 0 1 u v := by
    rw [aux_eq_lem_5305, aux_eq_lem_4961]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (auxDef_8631 γ 0 1 u v)
  linarith

end aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
