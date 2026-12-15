module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart22
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleSumEq1956
import Proofs.CoreArithmetic.PlacedTensorLiouvillePolyTotDegPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleProdEq240Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

def CoreArithmeticNs1004 (u J : ℕ) (D : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    TensorRestricts (R j) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem core_arithmetic_le_lem_6356 (h : ¬ FourPlaquetteInapproximable) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      CoreArithmeticNs1004 u J (L 0) ∧ MatrixLinearNs30 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (TensorLiouvilleNs182.tensor_liouville_eq_lem_20 ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, matrix_eq_zero_lem_168, hR⟩ := hu
  have h_supp_ne_hyp : (J : ℝ) ≤ 2 ^ u := matrix_eq_zero_lem_168.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, h_le_hyp_4022, hS⟩ := sum_exists_lem_136 hu2 h_supp_ne_hyp hR
  rcases Nat.eq_zero_or_pos J with rfl | h_lt_hyp_1466
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using h_le_hyp_4022, fun _ => ⟨0, u.zero_le, CoreArithmeticNs3876.mvpoly_poly_eq_lem_20.tensor_liouville_le_lem_2⟩⟩, hS⟩
  · exact ⟨L, J, h_lt_hyp_1466, matrix_eq_zero_lem_168, ⟨_, h_le_hyp_4022, fun j => ⟨(t j).p, (t j).hp,
      (TensorRestricts.smul _ _).trans (tensor_liouville_eq_lem_506 (t j)).tensor_liouville_le_lem_2⟩⟩, hS⟩

private theorem core_arithmetic_prop_lem_1714 {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (CoreArithmeticNs2748 → Q) → ℚ) :
    CoreArithmeticNs1646 ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using CoreArithmeticNs1646.core_arithmetic_eq_lem_2318 (c : ℤ) ((a : ℚ) • T)

theorem log_abs_sum_exists_lem {u J : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ)
    (hL : CoreArithmeticNs1004 u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (CoreArithmeticNs2748 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        IsSumProdMemPred2 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          CoreArithmeticNs2092 (H ^ k) (R P) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu h_step_hyp_13192 using hp
  choose H a ha0 h_mem_hyp_4096 h_mem_hyp_1664 using fun j => (h_step_hyp_13192 j).core_arithmetic_exists_lem_170
  choose b polynomial_rings_eq_lem_496 hb using fun c => core_arithmetic_lt_lem_66 (L c)
  obtain ⟨q, hqa, hqb, polynomial_rings_eq_lem_1442⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => polynomial_rings_eq_lem_496 c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(poly_tot_deg_mem_of_mvpoly_lem L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast polynomial_rings_eq_lem_1442) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then schemes_curves_prop_lem_20 L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos polynomial_rings_eq_lem_1442 k, by push_cast; gcongr; linarith, ?_⟩, ?_, log_sum_le_of_prime_lem_58 matrix_eq_zero_lem_168 hτ P⟩⟩⟩
  · rw [sum_eq_lem_1666 hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [core_arithmetic_eq_lem_22652, smul_sum, smul_ite, smul_zero] using sum_eq_of_card_lem_2 (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (core_arithmetic_prop_lem_1714 (hqb c) (L c)).witt_subspace_eq_lem_48 (hb c)) hpu
      (fun j => (core_arithmetic_prop_lem_1714 (hqa j) (R₀ j)).trans (h_mem_hyp_1664 j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((abs_sum_le_lem_40 τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem core_arithmetic_prop_lem_1464 {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs g → Fin 4 → ℕ) (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, CoreArithmeticNs2092 H (R s) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz s i))) (π : ConvexMeasureIndexNs2 g → Λ)
    (hm : TensorLiouvilleTellNs g → Λ) :
    CoreArithmeticNs2092 (H ^ g ^ 2) (push hm (sum_prod_eq_of_mvpoly_poly_lem R))
      (log_card_sum_eq_lem_8 (E := ConvexMeasureIncNs g × Fin 4 ⊕ TensorLiouvilleTellNs g)
        (Sum.elim (fun w b => π (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 b))) fun e b => cond b (hm e) (π (coreArithmeticDef_58 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q polynomial_rings_eq_lem_1442 h_ne_zero_hyp_4 hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => polynomial_rings_eq_lem_1442 s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => h_ne_zero_hyp_4 s).trans_eq (by simp)
  · have hz := core_arithmetic_prop_lem_3230 coreArithmeticDef_1762 (fun s => (q s : ℚ) • R s) sz log_height_finrank_log_le_lem_8 hq π hm
    simp only [prod_eq_lem_240] at hz
    exact hz

end CoreArithmeticNs552

end PlacedTensorLiouville
