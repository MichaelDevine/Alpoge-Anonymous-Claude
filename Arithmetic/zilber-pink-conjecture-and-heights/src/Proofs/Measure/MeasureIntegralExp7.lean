module
public import Proofs.Measure.MeasurableMeasureIntegral113
public import Proofs.Measure.MeasurableMeasureLog6
public import Proofs.Measure.MeasurableMeasureContinuous2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5138
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem of_nnreal_lem_306 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, hf⟩

private theorem aux_le_lem_5579 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_le_lem_249 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hlb : Real.log b ≤ 30 * L) (h_step_34078 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have h_step_14798 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have aux_sym_989 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 aux_sym_989) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have aux_sym_7560 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem aux_eq_lem_9967 (η : ℝ) (l : ℝ) :
    (fun μ => (auxDef_1085 η (μ / l)).toNNReal) = fun μ => nnrealDef_2 η (μ / l) := by
  funext μ
  simp only [nnrealDef_2, aux_sym_6634, auxDef_1085]
  rw [max_comm]

theorem integral_exp_le_lem_13 (hP : logDef_142) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    AuxNs6363 ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.AuxNs381 (a ^ c) (Real.exp L) → ω.AuxNs397 Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    AuxNs2627 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_204 L (nnrealDef_2 η) (μ / l))
      (fun _ => q) (l * (∫ x, (nnrealDef_204 L (nnrealDef_2 η) x : ℝ)) * Real.log q + l * L ^ c₁) (L ^ c₁ / S) := by
  obtain ⟨aux_sym_6792, h_step_19776⟩ := hP
  obtain ⟨aux_sym_10075, h_step_12642⟩ := measurable_log_le_lem (3 * aux_sym_6792)
  obtain ⟨aux_sym_6769, hchain⟩ := measurable_integral_ne_zero_lem (aux_sym_10075 + 3)
  refine ⟨aux_sym_6792 + aux_sym_10075 + aux_sym_6769 + 60, ?_⟩
  intro c hc w ω S G L η l a Y b q _ _ hreg hL h_step_34078 h_step_40934 hLc hη aux_sym_600 h_step_44797 h_step_16026 hla h_step_53827 haG hW hT h_step_29513 hlb h_step_34073 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have aux_sym_9303 : (1 : ℝ) ≤ L := by linarith
  have h_step_48520 : aux_sym_6792 ≤ c := by omega
  have h_step_14040 : aux_sym_10075 ≤ c := by omega
  have h_step_43568 : aux_sym_6769 ≤ c := by omega
  have h_step_42612 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : L ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ aux_sym_9303 (by omega : 2 ≤ c)).trans hLc
  have aux_sym_2854 : L ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have h_step_14446 : (10000 : ℝ) ≤ L ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have aux_sym_7299 : 10000 * L ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h_step_14446 (by linarith)
  have h_step_23772 : 1000000 * L ≤ L ^ 4 := by
    calc 1000000 * L = (10000 * L) * 100 := by ring
      _ ≤ L ^ 3 * L := mul_le_mul aux_sym_7299 hL (by norm_num) (by positivity)
      _ = L ^ 4 := by ring
  have h_step_54948 : 100 * (250 * L) ≤ √S := by linarith
  have h_step_8232 : L ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact aux_sym_2854.trans h2
  have h_step_48027 : 250 * L ≤ S := by linarith
  have h_step_29653 : L ^ aux_sym_10075 ≤ S := (pow_le_pow_right₀ aux_sym_9303 h_step_14040).trans (hLc.trans hq4)
  have h_step_11708 : L ^ aux_sym_6769 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ aux_sym_9303 h_step_43568).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_step_53566 : (100 : ℝ) ≤ l := by linarith
  have aux_sym_2961 : (1 : ℝ) ≤ l := by linarith
  have aux_sym_7560 : (2 : ℝ) ≤ l := by linarith
  have h_step_18322 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 h_step_42612).trans h_step_16026
  have h_step_23307 : S ^ aux_sym_6792 ≤ l := (pow_le_pow_right₀ hS1 h_step_48520).trans h_step_16026
  have h_step_40934 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (aux_le_lem_5579 aux_sym_2961 hla hk).trans haG
  have h_step_5984 : l ^ aux_sym_6792 ≤ (Y : ℝ) := (aux_le_lem_5579 aux_sym_2961 hla h_step_48520).trans h_step_53827
  have h_step_18222 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ aux_sym_6792 ≤ (P : ℝ) ∧ Real.log P ≤ L ∧
      (P : ℝ) ≤ Real.exp L := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have h_step_6649 : l ^ 2 ≤ (P : ℝ) := (aux_le_lem_5579 aux_sym_2961 hla (by omega : 2 ≤ c)).trans h1
    have h_step_5230 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have h_step_7046 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right aux_sym_7560 (by linarith)
    refine ⟨h_step_6649, by linarith [h_step_7046, show l ^ 2 = l * l by ring], (aux_le_lem_5579 aux_sym_2961 hla h_step_48520).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp L) := Real.log_le_log h_step_5230 h2
      _ = L := Real.log_exp L
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have h_step_30172 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have h_step_5094 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_56132 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have h_step_5230 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := h_step_29513 P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left h_step_5094 h_step_5230
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have h_step_48964 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_le_lem_249 (NeZero.ne b) hS1 aux_sym_9303 hlb h_step_34078
  have h_step_40412 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨h_step_48964.trans h_step_48027, fun P hP => ?_⟩
    push_cast
    have := h_step_56132 P hP
    have h_step_19901 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have h_step_4966 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast
      rw [pow_one]
      linarith [h_step_56132 P hP]
  have h_step_40367 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have h_step_7542 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.aux_sym_9979 P hP
    have h1 := h_step_29513 P hP
    have h_step_52096 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have aux_sym_10106 : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have h_step_32314 : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left aux_sym_10106 h_step_32314
      linarith
    linarith
  have hW' : ω.AuxNs381 (l ^ aux_sym_6792) (Real.exp (250 * L)) := fun P hP =>
    ⟨(h_step_18222 P hP).2.2.1, (h_step_18222 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : ω.AuxNs397 Y (S ^ aux_sym_6792)⁻¹ := by
    intro P hP
    obtain ⟨h1, h2⟩ := hT P hP
    refine ⟨h1, h2.trans ?_⟩
    have hinv : (S ^ c)⁻¹ ≤ (S ^ aux_sym_6792)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_step_48520)
    have hY : (0 : ℝ) ≤ Y := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  obtain ⟨U, h_step_14736, aux_sym_8118, hUI, h_step_9187⟩ := h_step_19776 w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW' hT' h_step_54948 h_step_23307
    (h_step_40934 2 (by norm_num)) (h_step_40934 3 (by norm_num)) (h_step_40934 4 le_rfl) h_step_5984 h_step_40412 h_step_48964
  have h_step_660 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => (h_step_18222 P hP).2.2.2.1
  have h_step_54874 : 250 * L ≤ L ^ 3 := by linarith
  have h_step_52351 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * L ^ (3 * aux_sym_6792)) (200 / S) := by
    refine of_nnreal_lem_306 h_step_9187 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h_step_54874 aux_sym_6792
  have h_step_11974 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.aux_sym_9979 P hP, (h_step_18222 P hP).2.1⟩
  have ht := h_step_12642 w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_step_34078 h_step_660 h_step_29653
    (by linarith) h_step_18322 (h_step_40934 2 (by norm_num)) (h_step_40934 4 le_rfl) (h_step_48964.trans h_step_48027) hη aux_sym_600 h_step_44797 aux_sym_7560 h_step_11974 h_step_4966 h_step_40367 rfl
    h_step_14736 aux_sym_8118 hUI h_step_52351
  rw [aux_eq_lem_9967] at ht
  have h_step_6479 : 0 < η := hη
  have ht' : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_2 η (μ / l))
      (fun _ => b ^ 6) (l * L ^ (aux_sym_10075 + 3)) (L ^ (aux_sym_10075 + 3) / S) := by
    refine of_nnreal_lem_306 ht ?_ ?_
    · have h_step_40477 : 0 ≤ l * L ^ aux_sym_10075 := by positivity
      calc l * L ^ aux_sym_10075 / η = (l * L ^ aux_sym_10075) * (1 / η) := by ring
        _ ≤ (l * L ^ aux_sym_10075) * L := mul_le_mul_of_nonneg_left      h_step_44797 h_step_40477
        _ ≤ (l * L ^ aux_sym_10075) * L ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ aux_sym_9303 (by norm_num)) h_step_40477
        _ = l * L ^ (aux_sym_10075 + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ L ^ (aux_sym_10075 + 3) := by
        have h2 : L ^ 3 ≤ L ^ (aux_sym_10075 + 3) := pow_le_pow_right₀ aux_sym_9303 (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * L := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ L ^ (aux_sym_10075 + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω S G L l b (nnrealDef_2 η) hreg hL h_step_34078 h_step_660 h_step_11708 h_step_18322 (h_step_40934 2 (by norm_num))
    (fun P hP => (h_step_18222 P hP).1) (measurable_lem_150 η) (aux_le_lem_8100 hη)
    (fun x hx => aux_le_lem_6505 hη aux_sym_600 x hx) (fun x hx => aux_mem_lem_900 hη aux_sym_600 aux_sym_7560 x hx) h_step_29513 hlb ht' q h_step_34073
    hbq hlq
  refine of_nnreal_lem_306 hc ?_ ?_
  · have : l * L ^ aux_sym_6769 ≤ l * L ^ (aux_sym_6792 + aux_sym_10075 + aux_sym_6769 + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9303 (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ aux_sym_9303 (by omega)) (by linarith)
