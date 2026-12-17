module
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.Finset.FinsetSum30
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableMeasureLog9
public import Proofs.Measure.MeasurableContinuousLogLt2
public import Proofs.Measure.MeasureLogNnreal19
public import Proofs.Measure.MeasureLogEnnreal
public import Proofs.General.ExpLog5
public import Proofs.Measure.MeasurableMeasureNnrealLe3
public import Proofs.Measure.MeasureLogNnrealLe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs1269
open aux_sym_9833.AuxNs38


theorem aux_lem_24632 {w : AuxNs1686} {ω : AuxNs26} {m h k q q₁ κ : ℕ} [NeZero q] [NeZero q₁]
    {S G wd r ℓ H₀ e₀ T : ℝ} (hreg : AuxNs6363 ω S G) (h_step_46769 : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_step_45511 : 0 < wd)
    (hr0 : 0 < r) (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h))
    (h_step_41471 : AuxNs2627 ω S (2 * m) (fun _ : Fin (2 ^ h) => q)) (h_step_40412 : AuxNs2627 ω S (2 * m) (fun _ : Unit => q₁))
    (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6) (h_step_47644 : (h : ℝ) ≤ 14 * m) (h_step_19773 : (m : ℝ) ^ 50 ≤ S)
    (h_step_265 : H₀ ≤ T + S ^ 30) (hT : T ≤ (m : ℝ) ^ 2 * wd * (200 * ℓ) ^ κ / 2) (h_step_41943 : T ≤ G / 2)
    (h_step_45833 : 4 * S ^ 47 ≤ wd) (h_step_35697 : 1 ≤ (m : ℝ) ^ 2 * (200 * ℓ) ^ κ) (he₀ : e₀ ≤ 9200 * (m : ℝ) ^ 2 / S)
    (h_step_3908 : w.AuxNs346 ω S (2 * m) (fun _ (_ : Unit) => fun i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) (fun _ => q₁) H₀ e₀) :
    w.AuxNs346 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
        (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal) (fun _ => q)
      ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹ := by
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_5689 : S ^ 50 ≤ G := hreg.2.1
  have hmp : ∀ j ≤ 50, (m : ℝ) ^ j ≤ S := fun j hj => (pow_le_pow_right₀ hm1 hj).trans h_step_19773
  have h_step_53419 : (m : ℝ) ≤ S := by simpa using hmp 1 (by norm_num)
  have hM2 := aux_le_lem_5007 h_step_46769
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
    apply aux_le_lem_1984 (by positivity) hS0.le
    have h1 : ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hA 4
    have h2 : (2 * (m : ℝ) ^ 6) ^ 4 = 16 * (m : ℝ) ^ 24 := by ring
    have h3 : 16 * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 25 := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ m by linarith) (pow_pos hm0 24).le
      linarith
    linarith [hmp 25 (by norm_num)]
  have ha : ∀ P ∈ ω.S, AuxNs5949 (2 * m) ((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P) :=
    fun _ _ => aux_lem_17401 h_step_46769 hk h_step_45511 hr0
  have h_step_45903 : ∀ P ∈ ω.S, ∀ i μ, (((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P i μ : ℝ≥0) : ℝ)
      ≤ logDef_8 (aux_sym_6783 m) := fun _ _ i μ => by
    simp only [Real.coe_toNNReal _ (aux_le_lem_7427 m k wd r μ i)]
    exact aux_le_lem_5128 h_step_46769 hk h_step_45511 hr0 μ i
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
  have hL := of_nnreal_lem_55 w hreg h_step_18774 h_step_36657 h_step_30238 hq₁ h_step_41471 h_step_40412 ha h_step_45903 hB he h_step_3908
  have hfeq : (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ) =>
      (aux_decl_55 (2 ^ h) a (logFinsetSumDef_17 m k wd r μ i / logDef_8 (aux_sym_6783 m))).toNNReal) =
      (fun P (α : Fin (2 ^ h)) i μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h *
        ((fun (_ : Nat.Primes) i μ => (logFinsetSumDef_17 m k wd r μ i).toNNReal) P i μ : ℝ) / logDef_8 (aux_sym_6783 m) - α))) := by
    funext P α i μ
    rw [aux_eq_lem_16305]
    simp only [Real.coe_toNNReal _ (aux_le_lem_7427 m k wd r μ i)]
    congr 2
    push_cast
    ring
  rw [hfeq]
  refine of_nnreal_lem_490 hL ?_ ?_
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

theorem log_sqrt_le_of_finset_lem_2 {m k B c Y : ℕ} {S G wd r ℓ : ℝ} (h_step_46769 : (10 : ℝ) ^ 6 ≤ m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_step_36967 : 1 ≤ wd) (hℓ : 200 ≤ ℓ) (h_step_27957 : Real.log m ≤ ℓ) (h_step_20545 : ℓ ≤ m)
    (h_step_15237 : ℓ ^ (c + 3) ≤ m) (hB : B ∈ Finset.Icc 2 (aux_sym_6783 m)) (hsq : (m : ℝ) ^ 4 ≤ Real.sqrt S)
    (h_step_12161 : (m : ℝ) ^ 4 ≤ S) (hS1 : 1 ≤ S) (aux_sym_6142 : (0 : ℝ) < k) (h_step_24711 : (k : ℝ) * ((k : ℝ) * S) ^ c ≤ wd)
    (hXY : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ c ≤ Y) (hG : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G) :
    2 ≤ B + 5 ∧ 2 * (B + 5) + 5 ≤ 2 * m ∧ ((aux_sym_5742 B : ℕ) : ℝ) ≤ Real.sqrt S ∧
      ((k : ℝ) * S) ^ c ≤ auxDef_8941 m wd r B / k ∧ auxDef_8941 m wd r B ^ c ≤ Y ∧ auxDef_8941 m wd r B ^ 3 ≤ G ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) ≤ S ∧
      (((Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B).toNNReal : ℝ≥0) : ℝ) *
        (10 * (aux_sym_5742 B : ℝ) / S) ≤ 1 / 2 ∧
      (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B * (2 * m * ℓ ^ 2) * ℓ ^ c ≤ G := by
  obtain ⟨aux_sym_4104, h_step_18645⟩ := Finset.mem_Icc.mp hB
  have hmN : 1000000 ≤ m := by exact_mod_cast (show ((1000000 : ℕ) : ℝ) ≤ m by norm_num at h_step_46769 ⊢; linarith)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_6812 : (0 : ℝ) ≤ ℓ := by linarith
  have h_step_45511 : (0 : ℝ) < wd := by linarith
  have aux_sym_6184 : B ≤ m := by unfold aux_sym_6783 at h_step_18645; omega
  have h_step_11238 : (B : ℝ) ≤ m := by exact_mod_cast aux_sym_6184
  have h_step_22131 : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
  have h_step_47213 : Real.log B ≤ ℓ := (Real.log_le_log (by linarith) h_step_11238).trans h_step_27957
  have hN := le_of_log_lem_45 aux_sym_4104 hℓ h_step_47213
  obtain ⟨h_step_30850, hW⟩ := log_le_lem_321 aux_sym_4104
  obtain ⟨h_step_48361, h_step_15332⟩ := aux_le_lem_9713 h_step_46769 aux_sym_4104 h_step_18645 hr h_step_45511
  rw [Real.coe_toNNReal _ h_step_30850]
  have h_step_8185 : 0 ≤ auxDef_8941 m wd r B := by linarith
  have h_step_42360 : auxDef_8941 m wd r B ≤ 2 * m * wd := by
    have h1 : 3 * m * wd / B ≤ 3 * m * wd / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h_step_22131
    have h2 : (0 : ℝ) ≤ m * wd := by positivity
    linarith
  have h_step_22054 : (B : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_11238 2
  have h_step_10881 : (aux_sym_5742 B : ℝ) ≤ 91 * (m : ℝ) ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_right h_step_22054 h_step_6812
    linarith
  have aux_sym_6804 : (0 : ℝ) ≤ aux_sym_5742 B := Nat.cast_nonneg _
  have h_step_31419 : Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B * aux_sym_5742 B ≤ 910 * ℓ := by
    have h1 := mul_le_mul hW hN aux_sym_6804 (by positivity)
    have h2 : 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) = 910 * ℓ := by
      field_simp; ring
    linarith
  have aux_sym_1236 : 91 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
    rw [pow_succ _ 3, mul_comm ((m : ℝ) ^ 3)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_3668 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hm1 hm0.le
    linarith
  have h_step_38127 : 91 * (m : ℝ) ^ 2 * ℓ ≤ 91 * (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_step_20545 (by positivity : (0 : ℝ) ≤ 91 * (m : ℝ) ^ 2)
    linarith
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2) h_step_36967
    linarith
  have h_step_41393 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
    rw [pow_succ _ 2]; linarith
  have hmm : 200 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show (200 : ℝ) ≤ m by linarith) hm0.le
    rw [sq]; linarith
  have h_step_36220 : 18200 * (m : ℝ) ≤ S := by linarith
  have h_step_10854 : auxDef_8941 m wd r B ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right aux_sym_3668 h_step_45511.le
    linarith
  refine ⟨by omega, by unfold aux_sym_6783 at h_step_18645; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [le_div_iff₀ aux_sym_6142]
    linarith
  · refine (pow_le_pow_left₀ h_step_8185 ?_ c).trans hXY
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd))
    linarith
  · calc auxDef_8941 m wd r B ^ 3 ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 3 := pow_le_pow_left₀ h_step_8185 h_step_10854 3
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ G := hG
  · have aux_sym_5852 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h_step_22131 2
      norm_num at this ⊢; linarith
    have h1 : 10 / (B : ℝ) ^ 2 ≤ 10 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) aux_sym_5852
    linarith
  · have h1 : Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B * (10 * (aux_sym_5742 B : ℝ) / S) =
        10 * (Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B * aux_sym_5742 B) / S := by ring
    rw [h1, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h_step_20545 (by norm_num : (0 : ℝ) ≤ 18200)
    linarith
  · have h_step_18726 : (0 : ℝ) ≤ 2 * m * ℓ ^ 2 := by positivity
    have h_step_55718 : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg  h_step_6812 c
    have s1 : (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r    B ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd) :=
      mul_le_mul h_step_10881 h_step_42360 h_step_8185 (by positivity)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s1 h_step_18726) h_step_55718
    have e1 : (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m     * wd) * (2 * m * ℓ ^ 2) * ℓ ^ c =
        364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3) :=   by ring
    have aux_sym_7098 := mul_le_mul_of_nonneg_left h_step_15237 (by positivity : (0 : ℝ) ≤ 364 * (m : ℝ) ^ 4 * wd)
    have hA : (2 : ℝ) ≤ (m : ℝ) ^ 3 * wd ^ 3 :=   by
      have h1 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ wd ^ 3 := one_le_pow₀   h_step_36967
      have := mul_le_mul h1 h2 (by norm_num) (by  positivity)
      linarith
    have aux_sym_9858 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd)
    have e2 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256  * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^ 3 * wd ^ 3)) := by ring
    have aux_sym_7858 : 364 * (m : ℝ) ^ 4 * wd * m = 364 * ((m : ℝ) ^ 5 * wd) := by ring
    have h_step_54353 : (0 : ℝ) ≤ (m : ℝ) ^ 5 * wd := by positivity
    calc (aux_sym_5742 B : ℝ) * auxDef_8941 m wd r B *     (2 * m * ℓ ^ 2) * ℓ ^ c
        ≤ (91 * (m : ℝ) ^ 2 * ℓ) * (2 * m * wd)   * (2 * m * ℓ ^ 2) * ℓ ^ c := s2
      _ = 364 * (m : ℝ) ^ 4 * wd * ℓ ^ (c + 3)    := e1
      _ ≤ 364 * (m : ℝ) ^ 4 * wd * m := aux_sym_7098
      _ = 364 * ((m : ℝ) ^ 5 * wd) := aux_sym_7858
      _ ≤ 256 * ((m : ℝ) ^ 5 * wd * ((m : ℝ) ^    3 * wd ^ 3)) := by linarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := e2.symm
      _ ≤ G := hG

end AuxNs1269
end aux_sym_9833
