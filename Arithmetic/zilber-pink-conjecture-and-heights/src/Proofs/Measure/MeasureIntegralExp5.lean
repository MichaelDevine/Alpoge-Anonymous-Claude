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
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem AuxNs1686.AuxNs346.aux_lem_196 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, hf⟩

theorem aux_le_lem_854 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem aux_eq_lem_16595 {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem aux_le_lem_7528 {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [aux_eq_lem_16595 hS] at h3

theorem log_le_lem_143 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (h_step_34078 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have h_step_14798 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have aux_sym_989 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 aux_sym_989) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have aux_sym_7560 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have aux_sym_10106 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [aux_sym_10106]
  linarith

theorem aux_le_lem_4406 {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (h_step_44797 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := h_step_44797.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem aux_le_lem_10665 {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (h_step_44797 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have aux_sym_9303 : 1 ≤ L := by linarith
  have aux_sym_600 : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 h_step_44797
    linarith
  have h_step_14446 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have h_step_13327 : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left aux_sym_600 (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ aux_sym_9303
  have h_step_2030 : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right h_step_2030 hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem integral_exp_le_lem_13 (hP : logDef_142) : ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    AuxNs6363 ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.AuxNs381 (a ^ c) (Real.exp L) → ω.AuxNs397 Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    AuxNs2627 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_204 L (nnrealDef_2 η) (μ / l))
      (fun _ => q) (l * (∫ x, (nnrealDef_204 L (nnrealDef_2 η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := measurable_log_le_lem (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := measurable_integral_ne_zero_lem (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL h_step_8232 h_step_22934 hLc h_step_25833 hη h_step_44797 h_step_16026 hla h_step_53827 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_step_47321
  have h_step_4953 : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have aux_sym_9303 : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_step_53566 : 100 ≤ l := by linarith
  have aux_sym_2961 : 1 ≤ l := by linarith
  have aux_sym_4153 : 1 ≤ a := aux_sym_2961.trans hla
  have aux_sym_2854 : L ^ 4 ≤ S := aux_le_lem_7528 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have aux_sym_5010 : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_step_47801 : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ aux_sym_9303 hm
  have h_step_48027 : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have h_step_21846 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have aux_sym_2090 : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ aux_sym_4153 (by omega)
  have h_step_36396 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (aux_sym_2090.trans (hPa P hP))
  have h_step_43924 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [h_step_36396 P hP]
  have h_step_7542 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, h_step_43924 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [h_step_43924 P hP]
    exact_mod_cast this
  have aux_sym_7803 : l ^ 2 ≤ G := (aux_le_lem_854 aux_sym_2961 hla (by norm_num)).trans haG
  have aux_sym_7114 : l ^ 3 ≤ G := (aux_le_lem_854 aux_sym_2961 hla (by norm_num)).trans haG
  have aux_sym_4670 : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have h_step_18322 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans h_step_16026
  have aux_sym_989 : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_989
  have h_step_1751 : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 aux_sym_989) h_step_1751⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 aux_sym_989⟩
  have h_step_20303 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_le_lem_143 aux_sym_989 hS1 aux_sym_9303 hlb h_step_8232
  have h_step_30172 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have h_step_40412 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨h_step_20303.trans h_step_48027, fun P hP => ?_⟩
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := h_step_30172
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : ω.AuxNs397 Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.AuxNs381 (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(aux_le_lem_854 aux_sym_2961 hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := h_step_47801 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans aux_sym_5010]
  obtain ⟨U, h_step_14736, aux_sym_8118, h_step_46199, h_step_19085⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_16026) aux_sym_7803 aux_sym_7114 aux_sym_4670
    ((aux_le_lem_854 aux_sym_2961 hla (by omega)).trans h_step_53827) h_step_40412 h_step_20303
  have h_step_635 : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_step_14446 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have h_step_18173 := h_step_19085.aux_lem_196 (mul_le_mul_of_nonneg_left h_step_635 (by linarith)) le_rfl
  have h_step_4966 : AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans h_step_30172
  have h_step_40367 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [h_step_43924 P hP]
    have h_step_51704 : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h_step_36874 : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have aux_sym_10652 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h_step_4953 2)
      have h_step_32314 : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have h_step_3501 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg h_step_32314 (by linarith)
      linarith
    push_cast
    linarith
  have h_step_7626 : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_step_47801 2 (by omega), hLc, aux_sym_5010]
  have h_step_4846 := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_step_8232 h_step_21846
    ((h_step_47801 c₂ (by omega)).trans (hLc.trans hq4)) h_step_7626
    h_step_18322 aux_sym_7803 aux_sym_4670 (h_step_20303.trans h_step_48027) h_step_25833 hη h_step_44797 (by linarith) h_step_7542 h_step_4966 h_step_40367 (by push_cast; ring) h_step_14736 aux_sym_8118 h_step_46199 h_step_18173
  have h_step_55675 : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_1085 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_2 η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [nnrealDef_2, aux_sym_6634, auxDef_1085]
    rw [max_comm]
  rw [h_step_55675] at h_step_4846
  have h_step_48040 := h_step_4846.aux_lem_196 (aux_le_lem_4406 (le_trans zero_le_one aux_sym_2961) aux_sym_9303 h_step_25833 h_step_44797 c₂)
    (aux_le_lem_10665 (lt_of_lt_of_le one_pos hS1) hL h_step_25833 h_step_44797 c₂)
  have h_step_39245 := hc₃ w ω S G L l b (nnrealDef_2 η) hreg hL h_step_8232 h_step_21846 (h_step_47801 c₃ (by omega) |>.trans hLc) h_step_18322 aux_sym_7803
    h_step_36396 (measurable_lem_150 η) (aux_le_lem_8100 h_step_25833) (fun x hx => aux_le_lem_6505 h_step_25833 hη x hx)
    (aux_mem_lem_900 h_step_25833 hη (by linarith)) hb hlb h_step_48040 q hq hbq hlq
  refine h_step_39245.aux_lem_196 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_step_47801 c₃ (by omega)) (le_trans zero_le_one aux_sym_2961))
  · exact div_le_div_of_nonneg_right (h_step_47801 c₃ (by omega)) hS0
