module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart9
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2904
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmeticEq
import Proofs.TensorLiouville.PlacedTensorLiouvilleSumEq1956
import Proofs.CoreArithmetic.PlacedTensorLiouvillePolyTotDeg
import Proofs.CoreArithmetic.PlacedTensorLiouvilleProdEq240

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

def CoreArithmeticNs1004 (u J : ℕ) (D : (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    TensorRestricts (R j) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem core_arithmetic_le_lem_6356 (h : ¬ FourPlaquetteInapproximable) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧ (J : ℝ) ≤ 2 ^ (δ * u) ∧
      CoreArithmeticNs1004 u J (L 0) ∧ MatrixLinearNs30 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ u : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * u) ∧ TensorLiouvilleNs160 u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u)) := by
    by_contra hc
    refine h (TensorLiouvilleNs182.tensor_liouville_eq_lem_20 ⟨δ, C₀ + 5, hδ.1, (not_eventually.1 hc).mono fun u hu J matrix_eq_zero_lem_168 hI => ?_⟩)
    exact hu ⟨J, matrix_eq_zero_lem_168, hI⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_ge_atTop 2]
  rintro u ⟨J, matrix_eq_zero_lem_168, hI⟩ hu
  have hJ' : (J : ℝ) ≤ 2 ^ u := by
    rw [← Real.rpow_natCast]
    exact matrix_eq_zero_lem_168.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2))
  obtain ⟨L, t, hL, hsplit⟩ := sum_exists_lem_136 hu hJ' hI
  rcases J.eq_zero_or_pos with rfl | h_lt_hyp_1466
  ·
    refine ⟨L, 1, one_pos, ?_, ⟨fun _ => 0, by simpa using hL, fun _ => ⟨0, u.zero_le, CoreArithmeticNs3876.mvpoly_poly_eq_lem_20.tensor_liouville_le_lem_2⟩⟩, hsplit⟩
    exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg)
  · exact ⟨L, J, h_lt_hyp_1466, matrix_eq_zero_lem_168, ⟨_, hL, fun j => ⟨_, (t j).hp, (TensorRestricts.smul _ _).trans (tensor_liouville_eq_lem_506 (t j)).tensor_liouville_le_lem_2⟩⟩, hsplit⟩

private theorem core_arithmetic_prop_lem_1714 {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (CoreArithmeticNs2748 → Q) → ℚ) :
    CoreArithmeticNs1646 ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using CoreArithmeticNs1646.core_arithmetic_eq_lem_2318 c ((a : ℚ) • T)

theorem log_abs_sum_exists_lem {u J : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (hL : CoreArithmeticNs1004 u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (CoreArithmeticNs2748 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        IsSumProdMemPred2 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ CoreArithmeticNs2092 (H ^ k) (R P) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R, hR, hres⟩ := hL
  choose p hp hres using hres
  choose a ha hres using fun j => (hres j).core_arithmetic_exists_lem_170.choose_spec.imp fun _ h => And.intro h.1 h.2.2
  choose b hb hint using fun c => core_arithmetic_lt_lem_66 (L c)
  set q := (∏ j, a j) * ∏ c, b c with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := Nat.mul_pos (prod_pos fun j _ => ha j) (prod_pos fun c _ => hb c)
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 polynomial_rings_eq_lem_1442
  have hL' : ∀ c, Integral (((q : ℚ) • L) c) := fun c =>
    (core_arithmetic_prop_lem_1714 ((dvd_prod_of_mem b (mem_univ c)).mul_left _) _).witt_subspace_eq_lem_48 (hint c)
  have hR' : ∀ j, CoreArithmeticNs3876 coreArithmeticDef_1762 (((q : ℚ) • R) j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e := fun j =>
    (core_arithmetic_prop_lem_1714 ((dvd_prod_of_mem a (mem_univ j)).mul_right _) _).trans (hres j)
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(poly_tot_deg_mem_of_mvpoly_lem L R c o z : ℝ)| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, by linarith, fun k τ hτ => ⟨fun P => ∑ ν, if ∑ i, (ν i).elim 0 p = P.1 then schemes_curves_prop_lem_20 L R τ ν else 0,
    fun P e => _, ?_, fun P => ⟨fun _ => ?_, ⟨q ^ k, pow_pos polynomial_rings_eq_lem_1442 k, ?_, ?_⟩, ?_, log_sum_le_of_prime_lem_58 matrix_eq_zero_lem_168 hτ P⟩⟩⟩
  · rw [sum_eq_lem_1666 hR, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    have : ∑ i, (ν i).elim 0 p ≤ u * k := by
      refine (sum_le_card_nsmul _ _ u fun i _ => ?_).trans_eq (by simp [mul_comm])
      cases ν i <;> simp [hp]
    rw [Fintype.sum_eq_single (⟨_, Nat.lt_succ_of_le this⟩ : Fin (u * k + 1)), ite_eq_left rfl]
    exact fun P hP => ite_eq_right fun h => hP (Fin.ext h.symm)
  · positivity
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  · simpa [core_arithmetic_eq_lem_22652, smul_sum] using sum_eq_of_card_lem_2 (k := k) (Fintype.card_fin _) hL' hp hR' τ P
  · refine le_trans ?_ ((abs_sum_le_lem_40 τ).trans (pow_le_pow_left₀ hB0 (by linarith) k))
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    simp only [Finset.sum_apply, Rat.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
    split_ifs <;> simp

theorem core_arithmetic_prop_lem_1464 {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ] [DecidableEq Λ]
    (R : ConvexMeasureIncNs g → (CoreArithmeticNs2748 → Q) → ℚ) (sz : ConvexMeasureIncNs g → Fin 4 → ℕ) (log_height_finrank_log_le_lem_8 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, CoreArithmeticNs2092 H (R s) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz s i))) (π : ConvexMeasureIndexNs2 g → Λ) (hm : TensorLiouvilleTellNs g → Λ) :
    CoreArithmeticNs2092 (H ^ g ^ 2) (push hm (sum_prod_eq_of_mvpoly_poly_lem R))
      (log_card_sum_eq_lem_8 (E := ConvexMeasureIncNs g × Fin 4 ⊕ TensorLiouvilleTellNs g)
        (Sum.elim (fun w b => π (coreArithmeticDef_1676 w.1 (coreArithmeticDef_1762 w.2 b))) fun e b => cond b (hm e) (π (coreArithmeticDef_58 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq h_ne_zero_hyp_4 hR using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun s _ => (q s).cast_nonneg) fun s _ => h_ne_zero_hyp_4 s).trans_eq (by simp)
  · have := core_arithmetic_prop_lem_3230 coreArithmeticDef_1762 _ sz log_height_finrank_log_le_lem_8 hR π hm
    rw [prod_eq_lem_240] at this
    rw [Nat.cast_prod]
    exact this

end CoreArithmeticNs552

end PlacedTensorLiouville
