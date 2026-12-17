module
public import Proofs.Measure.MeasureGaloisNumberField307
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField302
public import Proofs.Measure.MeasureGaloisNumberField321
public import Proofs.Measure.MeasureLogSqrt23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
namespace AuxNs1269
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.AuxNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_24632 {w : AuxNs1686 L} {ω : AuxNs26} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} {β : L ≃ₐ[ℚ] L} (hreg : w.AuxNs6363 ω S G) (h_step_46769 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k)
    (h_step_45511 : 0 < wd) (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_step_41471 : w.AuxNs2627 ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_step_40412 : w.AuxNs2627 ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (h_step_47644 : (h : ℝ) ≤ 14 * m) (h_step_19773 : (m : ℝ) ^ 50 ≤ S)
    (h_step_265 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (h_step_41943 : T ≤ G / 2)
    (h_step_45833 : 4 * S ^ 47 ≤ wd) (h_step_35697 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (h_step_3908 : w.AuxNs346 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) β (fun _ => q₁)
      H₀ e₀) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_5689 : S ^ 50 ≤ G := hreg.1.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_step_19773
  have h_step_53419 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := aux_sym_9833.AuxNs1269.aux_le_lem_5007 h_step_46769
  have hmw : (12 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) ∧ (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by
    have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_step_46769 ⊢; linarith)
    unfold aux_sym_10891
    constructor
    · exact_mod_cast (show 12 ≤ 4 * (aux_sym_6783 m + 1) by omega)
    · exact_mod_cast (show 4 * (aux_sym_6783 m + 1) ≤ m by unfold aux_sym_6783; omega)
  have h_step_36657 : 1 ≤ logDef_8 (aux_sym_6783 m) := by
    unfold logDef_8
    have h1 : Real.log 2 ≤ Real.log (aux_sym_10891 (aux_sym_6783 m) : ℝ) := Real.log_le_log (by norm_num) (by linarith [hmw.1])
    have := Real.log_two_gt_d9
    linarith
  have h_step_30238 : logDef_8 (aux_sym_6783 m) ≤ S := by
    unfold logDef_8
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < aux_sym_10891 (aux_sym_6783 m) by linarith [hmw.1])
    have h2 : 6 * (m : ℝ) ≤ S := by
      have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
      linarith [hmp 2 (by norm_num)]
    linarith [hmw.2]
  have h_step_18774 : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply aux_sym_9833.AuxNs1269.aux_le_lem_1984 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, AuxNs5949 (2 * m) ((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P) :=
    fun _ _ => aux_sym_9833.AuxNs1269.aux_lem_17401 h_step_46769 hk h_step_45511 hr0
  have h_step_45903 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ logDef_8 (aux_sym_6783 m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (aux_le_lem_7427 m k wd r μ i)]
    exact aux_sym_9833.AuxNs1269.aux_le_lem_5128 h_step_46769 hk h_step_45511 hr0 μ i
  have h_step_20465 : (h : ℝ) * S ^ 46 ≤ S ^ 47 := by
    rw [pow_succ S 46, mul_comm (S ^ 46)]
    have := mul_le_mul_of_nonneg_left (show (14 : ℝ) ≤ m by linarith) hm0.le
    exact mul_le_mul_of_nonneg_right (by linarith [hmp 2 (by norm_num)]) (by positivity)
  have h_step_32224 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_26481 : 4 * S ^ 47 ≤ S ^ 50 := by
    rw [show S ^ 50 = S ^ 3 * S ^ 47 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h_step_4953 3)) (by positivity)
  have hB : H₀ + h * S ^ 46 ≤ G := by linarith
  have hE : e₀ + 3 * h / S ≤ 9242 * (m : ℝ) ^ 2 / S := by
    have h1 : 3 * (h : ℝ) / S ≤ 42 * (m : ℝ) ^ 2 / S := by
      apply div_le_div_of_nonneg_right _ hS0.le
      have := mul_le_mul_of_nonneg_left hm1 hm0.le
      linarith
    have h2 : 9200 * (m : ℝ) ^ 2 / S + 42 * (m : ℝ) ^ 2 / S = 9242 * (m : ℝ) ^ 2 / S := by ring
    linarith
  have h_step_53876 : (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]
    linarith [mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2)]
  have h_step_31709 : 18485 * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show (18485 : ℝ) ≤ m by linarith) (pow_pos hm0 8).le
    linarith
  have he : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 1 := by
    have h1 : (2 : ℝ) ^ h * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S :=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans h_step_53876
    have h2 : 18484 * (m : ℝ) ^ 8 / S ≤ 1 := by
      rw [div_le_one hS0]; linarith [hmp 9 (by norm_num)]
    linarith
  have hL := aux_sym_9833.Field.AuxNs305.of_nnreal_lem_55 w hreg h_step_18774 h_step_36657 h_step_30238 hq₁ h_step_41471 h_step_40412 ha h_step_45903 hB he h_step_3908
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P i μ : ℝ) / logDef_8 (aux_sym_6783 m) - α))) := by
    funext P α i μ
    rw [aux_sym_9833.AuxNs1269.aux_eq_lem_16305]
    simp only [Real.coe_toNNReal _ (aux_le_lem_7427 m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine aux_sym_9833.Field.AuxNs305.AuxNs1269.of_nnreal_lem_490 hL ?_ ?_
  · have hsum : H₀ + h * S ^ 46 ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_step_35697 h_step_45511.le
      linarith
    have h_step_54353 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ := by
      have := mul_le_mul_of_nonneg_left h_step_35697 h_step_45511.le
      linarith
    calc (2 : ℝ) ^ h / logDef_8 (aux_sym_6783 m) * (H₀ + h * S ^ 46)
        ≤ (2 : ℝ) ^ h / logDef_8 (aux_sym_6783 m) * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_step_36657) h_step_54353
      _ = (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  · have h1 : (2 : ℝ) ^ h / logDef_8 (aux_sym_6783 m) * (e₀ + 3 * h / S) ≤ 18484 * (m : ℝ) ^ 8 / S := by
      have h_step_4308 : (0 : ℝ) ≤ 9242 * (m : ℝ) ^ 2 / S := by positivity
      calc (2 : ℝ) ^ h / logDef_8 (aux_sym_6783 m) * (e₀ + 3 * h / S)
          ≤ (2 : ℝ) ^ h / logDef_8 (aux_sym_6783 m) * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ (2 : ℝ) ^ h * (9242 * (m : ℝ) ^ 2 / S) :=
            mul_le_mul_of_nonneg_right (div_le_self (by positivity) h_step_36657) h_step_4308
        _ ≤ 18484 * (m : ℝ) ^ 8 / S := h_step_53876
    have h2 : 18484 * (m : ℝ) ^ 8 / S + 1 / S ≤ (m : ℝ) ^ 9 / S := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hS0.le
      have : (1 : ℝ) ≤ (m : ℝ) ^ 8 := one_le_pow₀ hm1
      linarith
    have h3 : (m : ℝ) ^ 9 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hS0 (by positivity)]
      have := hmp 39 (by norm_num)
      calc (m : ℝ) ^ 9 * (m : ℝ) ^ 30 = (m : ℝ) ^ 39 := by ring
        _ ≤ 1 * S := by linarith
    linarith

end AuxNs1269
end aux_sym_9833.Field.AuxNs305
