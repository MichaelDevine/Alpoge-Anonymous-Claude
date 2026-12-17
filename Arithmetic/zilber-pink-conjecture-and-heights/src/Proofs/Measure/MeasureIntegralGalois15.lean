module
public import Proofs.Measure.MeasurableMeasureIntegralLe58
public import Proofs.Measure.MeasurableMeasureGaloisLe11
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureContinuous2
public import Proofs.Measure.MeasureIntegralExp5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1686.AuxNs346.aux_lem_196 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, aux_sym_706, hfe.trans he, hf⟩

set_option maxHeartbeats 800000 in
theorem integral_exp_le_lem_13 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : logDef_142 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 η l a : ℝ) (Y b q : ℕ) [NeZero b] [NeZero q],
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 100 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → Real.log G ≤ aux_sym_899 → aux_sym_899 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ aux_sym_899 → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.AuxNs381 (a ^ c) (Real.exp aux_sym_899) → w.AuxNs1736 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * aux_sym_899 →
    w.AuxNs2627 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_204 aux_sym_899 (nnrealDef_2 η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * aux_sym_899 ^ c) (aux_sym_899 ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := measurable_log_le_lem L (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := measurable_integral_ne_zero_lem L (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω β S G aux_sym_899 η l a Y b q _ _ hreg aux_sym_10160 hL h_step_8232 h_step_22934 hLc h_step_25833 hη h_step_14866 h_step_16026 hla h_step_53827 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_step_47321
  have h_step_4953 : 100 ≤ S := hreg.1.1
  have hd : (Fintype.card w.D : ℝ) ≤ aux_sym_899 := w.card_le_lem_138.trans aux_sym_10160
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have aux_sym_9303 : 1 ≤ aux_sym_899 := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_step_53566 : 100 ≤ l := by linarith
  have aux_sym_2961 : 1 ≤ l := by linarith
  have aux_sym_4153 : 1 ≤ a := aux_sym_2961.trans hla
  have aux_sym_2854 : aux_sym_899 ^ 4 ≤ S := aux_le_lem_7528 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have aux_sym_5010 : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_step_47801 : ∀ m : ℕ, m ≤ c → aux_sym_899 ^ m ≤ aux_sym_899 ^ c := fun m hm => pow_le_pow_right₀ aux_sym_9303 hm
  have h_step_48027 : 250 * aux_sym_899 ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have h_step_21846 : ∀ P ∈ ω.S, Real.log P ≤ aux_sym_899 := fun P hP => by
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
  have h_step_20303 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * aux_sym_899 := log_le_lem_143 aux_sym_989 hS1 aux_sym_9303 hlb h_step_8232
  have h_step_30172 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have h_step_33734 : aux_sym_899 * (250 * aux_sym_899) ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 2]
  have h_step_40412 : w.AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · calc (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ (Fintype.card w.D : ℝ) * (250 * aux_sym_899) :=
            mul_le_mul_of_nonneg_left h_step_20303 aux_sym_6653
        _ ≤ aux_sym_899 * (250 * aux_sym_899) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ S := h_step_33734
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
  have hT₁ : w.AuxNs1736 ω Y (S ^ c₁)⁻¹ :=
    AuxNs1686.AuxNs1736.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hT
  have hW₁ : ω.AuxNs381 (l ^ c₁) (Real.exp (250 * aux_sym_899)) := fun P hP => by
    refine ⟨(aux_le_lem_854 aux_sym_2961 hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * aux_sym_899) ≤ √S := by
    have h4 : aux_sym_899 ^ 4 ≤ aux_sym_899 ^ c := h_step_47801 4 (by omega)
    have h3 : 25000 * aux_sym_899 ≤ aux_sym_899 ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans aux_sym_5010]
  obtain ⟨U, h_step_14736, aux_sym_8118, h_step_46199, h_step_19085⟩ := hc₁ w ω β S G (250 * aux_sym_899) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_16026) aux_sym_7803 aux_sym_7114 aux_sym_4670
    ((aux_le_lem_854 aux_sym_2961 hla (by omega)).trans h_step_53827) h_step_40412 h_step_20303
  have h_step_635 : (250 * aux_sym_899) ^ c₁ ≤ aux_sym_899 ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_step_14446 : (100 : ℝ) * 100 ≤ aux_sym_899 * aux_sym_899 := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * aux_sym_899 ≤ (aux_sym_899 * aux_sym_899) * aux_sym_899 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = aux_sym_899 ^ 3 := by ring
  have h_step_18173 := h_step_19085.aux_lem_196 (mul_le_mul_of_nonneg_left h_step_635 (by linarith)) le_rfl
  have h_step_4966 : w.AuxNs2627 ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      have aux_sym_10106 : (Fintype.card w.D : ℝ) * (6 * Real.log b) ≤ (Fintype.card w.D : ℝ) * (250 * aux_sym_899) :=
        mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
      have h7 : (Fintype.card w.D : ℝ) * (250 * aux_sym_899) ≤ aux_sym_899 * (250 * aux_sym_899) := mul_le_mul_of_nonneg_right hd (by linarith)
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
  have h_step_7626 : 100 * aux_sym_899 ≤ √S := by
    have h1 : 100 * aux_sym_899 ≤ aux_sym_899 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_step_47801 2 (by omega), hLc, aux_sym_5010]
  have h_step_4846 := hc₂ w ω β S G aux_sym_899 l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg aux_sym_10160 (by linarith) h_step_8232 h_step_21846
    ((h_step_47801 c₂ (by omega)).trans (hLc.trans hq4)) h_step_7626
    h_step_18322 aux_sym_7803 aux_sym_4670 (h_step_40412 ()).1 h_step_25833 hη h_step_14866 (by linarith) h_step_7542 h_step_4966 h_step_40367 (by push_cast; ring) h_step_14736 aux_sym_8118 h_step_46199 h_step_18173
  have h_step_55675 : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_1085 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_2 η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [nnrealDef_2, aux_sym_6634, auxDef_1085]
    rw [max_comm]
  rw [h_step_55675] at h_step_4846
  have h_step_48040 := h_step_4846.aux_lem_196 (aux_le_lem_4406 (le_trans zero_le_one aux_sym_2961) aux_sym_9303 h_step_25833 h_step_14866 c₂)
    (aux_le_lem_10665 (lt_of_lt_of_le one_pos hS1) hL h_step_25833 h_step_14866 c₂)
  have h_step_39245 := hc₃ w ω β S G aux_sym_899 l b (nnrealDef_2 η) hreg aux_sym_10160 hL h_step_8232 h_step_21846 (h_step_47801 c₃ (by omega) |>.trans hLc) h_step_18322 aux_sym_7803
    h_step_36396 (measurable_lem_150 η) (aux_le_lem_8100 h_step_25833) (fun x hx => aux_le_lem_6505 h_step_25833 hη x hx)
    (aux_mem_lem_900 h_step_25833 hη (by linarith)) hb hlb h_step_48040 q hq hbq hlq
  refine h_step_39245.aux_lem_196 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_step_47801 c₃ (by omega)) (le_trans zero_le_one aux_sym_2961))
  · exact div_le_div_of_nonneg_right (h_step_47801 c₃ (by omega)) hS0

end aux_sym_9833.Field.AuxNs305
