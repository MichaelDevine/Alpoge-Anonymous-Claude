import Proofs.CoreArithmetic.CoreArithmeticNs3922MvpolyPolyExp

noncomputable section

open PowerSeries Finset

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CombinatoricsGraphNs860
open Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs3922

variable {R : Type} [CommRing R]

theorem combinatorics_graph_prop_of_sum_lem_42 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, mvpolyPolyExpDef ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, mvpolyPolyExpDef ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [mvpolyPolyExpDef, hP0]
    exact prop_fld_1244
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with h_step_hyp_60652
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with h_step_hyp_43226
    have hP1 : mvpolyPolyExpDef ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have val_fld_2864 : constantCoeff T = 0 := by simp [h_step_hyp_60652, hP0]
    have hT : mvpolyPolyExpDef ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (sum_le_of_mvpoly_poly_lem_12 hr0 W _ _).trans ?_
      have h_abs_hyp_36 : ∀ j ∈ range a, mvpolyPolyExpDef ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have h_ne_hyp_46 : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc mvpolyPolyExpDef ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := core_arithmetic_le_lem_4314 hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := core_arithmetic_le_lem_660 prop_fld_1244 hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j h_ne_hyp_46) prop_fld_1244
      refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have h_step_hyp_50318 : mvpolyPolyExpDef ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (core_arithmetic_le_lem_4082 hr0 W hP0 val_fld_2864).trans
        (mul_le_mul ih hT (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W T) prop_fld_1244)
    have h_le_hyp_1480 : mvpolyPolyExpDef ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc mvpolyPolyExpDef ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := core_arithmetic_le_lem_4314 hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := core_arithmetic_le_lem_660 hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : mvpolyPolyExpDef ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (sum_le_of_mvpoly_poly_lem_12 hr0 (W + 1) _ _).trans ?_
      have h_abs_hyp_36 : ∀ i ∈ L, mvpolyPolyExpDef ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have h_finite_hyp_36 : mvpolyPolyExpDef ν r W (Y ^ f i) ≤ 2 ^ K :=
          (polynomial_rings_le_of_mvpoly_poly_lem_186 hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have h_tot_deg_le_hyp_60 : mvpolyPolyExpDef ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (polynomial_rings_le_of_mvpoly_poly_lem_186 hr0 hν W hP1 (g i)).trans (hpow2 prop_fld_1244 hδ1 _ (hg i hi))
        have mvpoly_poly_tot_deg_le_lem_206 : mvpolyPolyExpDef ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (polynomial_rings_le_of_mvpoly_poly_lem_106 hr0 W _ _).trans (mul_le_mul h_finite_hyp_36 h_tot_deg_le_hyp_60 (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 W _) (by positivity))
        calc mvpolyPolyExpDef ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * mvpolyPolyExpDef ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              core_arithmetic_le_lem_3378 hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((core_arithmetic_le_lem_1740 hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 hr0)) (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : mvpolyPolyExpDef ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (core_arithmetic_le_lem_554 hr0 _ _ _).trans (add_le_add ((core_arithmetic_le_lem_554 hr0 _ _ _).trans (add_le_add h_le_hyp_1480 h_step_hyp_50318)) hS)
    rw [← hP]
    calc mvpolyPolyExpDef ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * mvpolyPolyExpDef ν r (W + 1) ((Y ^ b - 1) - P * T - S) := core_arithmetic_le_lem_3378 hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (polynomial_rings_le_of_mvpoly_poly_lem_64 hr0 _ _) hA
      _ ≤ δ := hineq

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CombinatoricsGraphNs860
