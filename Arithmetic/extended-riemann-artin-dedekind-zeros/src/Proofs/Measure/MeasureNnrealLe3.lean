module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_le_lem_1224 (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ aux_sym_637 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ aux_sym_4692 q₁' R' : ℕ, 0 < aux_sym_4692 ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ aux_sym_4692 ∧ (aux_sym_4692 : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * aux_sym_4692 ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      aux_sym_9400 h * aux_sym_3513 β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.aux_sym_4140.1
  have h_step_21241 : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_step_44833 : (8 : ℝ) ≤ sc.T := h_step_21241.trans hT
  clear h_step_21241 hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.fld_2271
  have hrN : (r : ℝ) ≤ aux_sym_637 β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.fld_1526
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
  have hN1 : (1 : ℝ) ≤ aux_sym_637 β r := hr1.trans hrN
  have h_step_36657 : 1 ≤ Θ := hN1.trans hR.fld_2346
  have h_step_38920 : (aux_sym_637 β r : ℝ) ≤ sc.T :=
    hR.fld_2346.trans ((le_self_pow₀ h_step_36657 (by omega)).trans hR.env.fld_1300)
  have h_step_55814 : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_step_15279 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h_step_55814 h_step_15279
  have h_step_34472 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_step_46380 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have h_step_48693 : (1 : ℝ) ≤ (4 : ℝ) ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le h_step_48693 this
    exact one_le_mul_of_one_le_of_one_le this h_step_15279
  have h_step_11659 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [aux_sym_3513]; push_cast; linarith
  have h_step_32447 : sc.T ^ (c₀ + 22) ≤ h := hR.env.aux_sym_10381
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_32447
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ h_step_36435 (by omega)).trans hR.env.fld_2759
  have aux_sym_1374 : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, h_step_34472, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have aux_sym_10106 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ aux_sym_9572 (by norm_num)
      linarith
    have h_step_24143 : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((aux_sym_637 β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ aux_sym_637 β r * (4 * ((aux_sym_637 β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ aux_sym_637 β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ aux_sym_637 β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) h_step_15279
    have := Nat.le_ceil ((4 : ℝ) ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * sc.G ^ 2 + 2 by
      unfold aux_sym_9400; positivity)
    have h_step_37184 : aux_sym_9400 h * (aux_sym_3513 β r : ℝ) ≤ 5 * sc.G := by
      unfold aux_sym_9400
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (aux_sym_3513 β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have aux_sym_7803 : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc aux_sym_9400 h * (aux_sym_3513 β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have aux_sym_7114 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end aux_sym_10207.AuxNs200.AuxNs1923
