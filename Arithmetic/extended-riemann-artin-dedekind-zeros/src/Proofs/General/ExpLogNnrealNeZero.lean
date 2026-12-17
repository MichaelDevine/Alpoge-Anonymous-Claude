module
public import Proofs.General.ExpLogSqrt5
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

theorem aux_ne_zero_lem_378 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : expDef_21 η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < logDef_54 η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have h_step_36794 : (1.33 : ℝ) = 133 / 100 := by norm_num
  have h_step_39396 : (1.47 : ℝ) = 147 / 100 := by norm_num
  have h_step_36220 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_step_36794] at h1
  rw [h_step_39396] at h2
  have aux_sym_6142 : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have h_step_17142 : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast h_step_17142.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [h_step_36220]; linarith)
    rwa [Real.log_exp] at this
  unfold logDef_54
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem aux_lem_24343 {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < logDef_54 η) (l : ℕ) : (nnrealDef_104 r g l).AuxNs149 m 0 (logDef_54 η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [nnrealDef_104]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [nnrealDef_104]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [nnrealDef_104]
    rw [if_neg (by have := hg k; omega)]
  · intro j k aux_sym_8036
    simp only [nnrealDef_104] at aux_sym_8036
    split_ifs at aux_sym_8036 with h
    · exact hs k (by omega)
    · exact absurd rfl aux_sym_8036

theorem log_lem_49 {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (logNnrealDef_4 r η k₀ i).AuxNs149 r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [logNnrealDef_4]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [logNnrealDef_4]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [logNnrealDef_4]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k aux_sym_8036
    simp only [logNnrealDef_4] at aux_sym_8036
    split_ifs at aux_sym_8036 <;> first
      | exact absurd rfl aux_sym_8036
      | exact ⟨by omega, by omega⟩

theorem aux_lem_31760 {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : expDef_78 cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : expDef_21 η m (fun α : AuxNs5398 m r Λ => auxDef_4350 f α) := by
  refine ⟨fun α k => ?_, fun α k aux_sym_8036 => ?_⟩
  · simp only [auxDef_4350]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [auxDef_4350] at aux_sym_8036
    have aux_sym_706 : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ aux_sym_706

theorem aux_le_lem_6467 {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (h_step_21851 : η ≤ 1 / 10000) (hβ : 0 < β) (h_step_10953 : β ≤ 1 / 500) (hP : expDef_78 cp m η f) :
    ∀ (α : AuxNs5398 m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), expDef_28 η β k → ⌊cp * m / 2⌋₊ ≤ auxDef_4350 f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have h_step_24143 : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have aux_sym_10764 : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have aux_sym_8200 := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, h_step_24143]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have aux_sym_8200 := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, h_step_24143]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have h_step_27763 : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_step_1592 := α.2
  simp only [auxDef_4350]
  omega

end aux_sym_10207.AuxNs259.AuxNs1498
