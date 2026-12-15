import Proofs.CoreArithmetic.WittSubspaceFieldNsKappa28
import Proofs.MatrixLinear.WittSubspaceFieldNsMatrixLinearMatrix
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart8
import Proofs.CoreArithmetic.EAbsLe2044Part2

namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open EffectiveAbcEngine E.CoreArithmeticNs3956

section IsArtinGaloisLePred26
variable {x y a b : ℕ}
private theorem core_arithmetic_le_lem_110 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem core_arithmetic_le_lem_46 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem core_arithmetic_le_lem_6642 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem core_arithmetic_le_lem_86 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := core_arithmetic_le_lem_6642 h' hab
  rw [pow_succ]
  omega
private theorem core_arithmetic_eq_zero_lem_2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  core_arithmetic_le_lem_86 h (b := 0) le_rfl (Nat.zero_le a)
private theorem sum_le_lem_10 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  core_arithmetic_le_lem_86 (core_arithmetic_le_lem_6642 h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end IsArtinGaloisLePred26

private theorem convex_measure_eq_lem_5070 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def IsInfPlaceFinPlaceLogHeightMemPred (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (kappa9 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def IsArtinGaloisLtPred76 (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def combinatoricsGraphDef (N q d t u : ℕ) : ℕ := 1024 * (IsInfPlaceFinPlaceLogHeightMemPred N q d t u * (d + 1)) * IsArtinGaloisLtPred76 N q

def coreArithmeticDef_2146 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (combinatoricsGraphDef N q d t u ^ 7 * (coreArithmeticDef_1244 N q t + 1) ^ 3)

structure ConvexMeasurePermNs (N q d t u z : ℕ) : Prop where
  abs_le_lem_2164 : 64 ≤ z
  prop_fld_824 : N ≤ coreArithmeticDef_1244 N q t + 1
  exp_le_lem_612 : N ≤ 2 ^ z
  core_arithmetic_eq_lem_5852 : q ≤ 2 ^ z
  card_le_lem_162 : d + 1 ≤ 2 ^ z
  matrix_linear_le_lem_810 : t ≤ 2 ^ z
  polynomial_rings_le_lem_1670 : u ≤ 2 ^ z
  l_le : kappa9 N q t ≤ 2 ^ z
  polynomial_rings_le_lem_132 : kappa8 N q ≤ 2 ^ z
  r_le : prod_eq_lem_196 N q t ≤ 2 ^ (2 * z)
  order : coreArithmeticDef_1244 N q t + 1 ≤ 2 ^ (2 * z)
  types : coreArithmeticDef_166 N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem core_arithmetic_le_lem_2780 (hN : 1 ≤ N) : coreArithmeticDef_1244 N q t + 1 = coreArithmeticDef_2898 N t ^ 2 * (2 * kappa6 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold coreArithmeticDef_2898; positivity) (by unfold kappa6; omega))

theorem core_arithmetic_le_lem_160 (hN : 1 ≤ N) : ConvexMeasurePermNs N q d t u (IsInfPlaceFinPlaceLogHeightMemPred N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hX : coreArithmeticDef_2898 N t ≤ kappa9 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ coreArithmeticDef_2898 N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ coreArithmeticDef_2898 N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * kappa8 N q ≤ kappa9 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (kappa9 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (core_arithmetic_le_lem_2780 (q := q) (t := t) hN).trans_le
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (hX.trans hl) 2) ((show 2 * kappa6 N q ≤ _ by omega).trans hl))
  have hr : prod_eq_lem_196 N q t ≤ coreArithmeticDef_2898 N t * (coreArithmeticDef_1244 N q t + 1) := by
    rw [prod_eq_lem_196, coreArithmeticDef_2898, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ kappa9 N q t by omega).trans hl
  unfold IsInfPlaceFinPlaceLogHeightMemPred
  refine ⟨by omega, ?_, core_arithmetic_le_lem_6642 hN' (by omega), core_arithmetic_le_lem_6642 hq (by omega), core_arithmetic_le_lem_6642 (log _) (by omega),
    core_arithmetic_le_lem_6642 ((show t ≤ _ by omega).trans hl) (by omega),
        core_arithmetic_le_lem_6642 (Nat.le_of_succ_le (log (u + 1))) (by omega),
    core_arithmetic_le_lem_6642 hl (by omega), core_arithmetic_le_lem_6642 ((show kappa8 N q ≤ _ by omega).trans hl) (by omega),
    core_arithmetic_le_lem_6642 (hr.trans (core_arithmetic_le_lem_110 (hX.trans hl) hm)) (by omega), core_arithmetic_le_lem_6642 hm (by omega),
        core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 hq hN') (by omega)⟩
  rw [core_arithmetic_le_lem_2780 hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold kappa6; omega))

theorem abs_le_lem_432 {V : ℕ} (hV : coreArithmeticDef_2502 N q d t + 2 + absDef_366 N q d t u ≤ V) :
    ∀ j, absDef_60 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [absDef_60]
  | 1 => by
    have := Nat.mul_le_mul_left d (show coreArithmeticDef_2502 N q d t ≤ V by omega)
    rw [absDef_60]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (abs_le_lem_432 hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t) + 2 +
        absDef_366 N q d t u ≤
      4 * (absDef_60 N q d t u (j + 1) + V) by omega)
    rw [absDef_60, pow_succ', mul_assoc]
    nlinarith

theorem ConvexMeasurePermNs.core_arithmetic_le_lem_104 (h : ConvexMeasurePermNs N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    polynomialRingsDef_92 N q d t u ≤ 2 ^ (2 ^ 9 * (P * (coreArithmeticDef_1244 N q t + 1))) ∧ kappa28 N q d t u ≤
        2 ^ (P * (coreArithmeticDef_1244 N q t + 1)) := by
  obtain ⟨hz, h_eq_hyp_1912, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : kappa11 N q d t ≤ 2 ^ (6 * z) := core_arithmetic_le_lem_6642
    (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hd) (core_arithmetic_le_lem_46 hN 2)) (sum_le_lem_10 hl hs)) (convex_measure_eq_lem_5070 1))
        (by omega)
  have hT : coreArithmeticDef_2268 N q d t ≤ 2 ^ (13 * z) := core_arithmetic_le_lem_6642
    (sum_le_lem_10 (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (sum_le_lem_10 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) hm) (convex_measure_eq_lem_5070 4))
        (sum_le_lem_10 hm (convex_measure_eq_lem_5070 1))) (sum_le_lem_10 hr
    (convex_measure_eq_lem_5070 1))) (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 8) ha)) (convex_measure_eq_lem_5070 5)) (by omega)
  have he : coreArithmeticDef_430 N q d t ≤ 2 ^ (7 * z) := core_arithmetic_le_lem_6642
    (core_arithmetic_le_lem_110 hd (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (sum_le_lem_10 hm (convex_measure_eq_lem_5070 1)) hN) (sum_le_lem_10 hl hs)) (convex_measure_eq_lem_5070 1)))
        (by omega)
  have hg : coreArithmeticDef_1526 N q t ≤ 2 ^ (4 * z) := core_arithmetic_le_lem_6642
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 hl hN) hr) (by omega)
  generalize hn : coreArithmeticDef_1244 N q t + 1 = n at h_eq_hyp_1912 ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := core_arithmetic_le_lem_6642 ((Nat.factorial_le_pow N).trans (core_arithmetic_le_lem_46 hN N))
        (Nat.mul_le_mul_left z h_eq_hyp_1912)
    exact core_arithmetic_le_lem_6642
      (core_arithmetic_le_lem_110 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 hg hr) (core_arithmetic_le_lem_110 he hd)) hd) (convex_measure_eq_lem_5070 4))
          (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10
      (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 8) (sum_le_lem_10 hN (convex_measure_eq_lem_5070 1))) (sum_le_lem_10 he (convex_measure_eq_lem_5070 1)))
          (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10
      (sum_le_lem_10 (sum_le_lem_10 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 16) (core_arithmetic_le_lem_46 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 1)) 2))
          (core_arithmetic_le_lem_110 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 1))
      (core_arithmetic_le_lem_46 hN 2))) (core_arithmetic_le_lem_110 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 1)) hN)) (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hN)) hd)
          (convex_measure_eq_lem_5070 3))) (sum_le_lem_10
      (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 16) (core_arithmetic_le_lem_46 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 1)) 2))
          (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10
      (sum_le_lem_10 (sum_le_lem_10 (convex_measure_eq_lem_5070 2) (core_arithmetic_le_lem_110 hy hd)) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 2)) hg) hy))
          (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110
      hg hy) hd)) hy) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 hr hy) hd)) (core_arithmetic_le_lem_110 hr hd))) hN) (convex_measure_eq_lem_5070 1)))
          (sum_le_lem_10 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hw)
      (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 64) (core_arithmetic_le_lem_46 (sum_le_lem_10 hd (convex_measure_eq_lem_5070 1)) 3))
          (sum_le_lem_10 hu (convex_measure_eq_lem_5070 1))) hN)))
      (convex_measure_eq_lem_5070 1))) (by omega)
  have hD : coreArithmeticDef_1994 N q d t ≤ 2 ^ (17 * z) := core_arithmetic_le_lem_6642
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 hN (sum_le_lem_10 hl hs)) hT) (by omega)
  have hw : (coreArithmeticDef_1994 N q d t + 2 * coreArithmeticDef_1244 N q t + 4) ^ (4 * coreArithmeticDef_1244 N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 (core_arithmetic_le_lem_6642 (b := 20 * z) (sum_le_lem_10 (sum_le_lem_10 hD (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hm)) (convex_measure_eq_lem_5070 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : coreArithmeticDef_2502 N q d t ≤ 2 ^ (100 * (z * n)) := core_arithmetic_le_lem_6642
    (sum_le_lem_10 hw (core_arithmetic_le_lem_110 (sum_le_lem_10 hm (convex_measure_eq_lem_5070 1)) hD)) (by omega)
  have hc : absDef_366 N q d t u ≤ 2 ^ (150 * (z * n)) := core_arithmetic_le_lem_6642
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 hd hN) (sum_le_lem_10 hu (convex_measure_eq_lem_5070 1)))
        (sum_le_lem_10 (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hT) (sum_le_lem_10
    (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) ha) he) (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) ha))) hT)
        (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hκ) hN))) (by
    omega)
  have hE : absDef_60 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact core_arithmetic_le_lem_6642 (((Nat.le_add_right _ _).trans (abs_le_lem_432 le_rfl (d + 1))).trans (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46
      (core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (sum_le_lem_10 (sum_le_lem_10 hκ (convex_measure_eq_lem_5070 2)) hc))) (by omega)
  have h_exp_le_hyp_114 := (mono_abs_exists_lem_4 N q d t u (Nat.le_succ d)).trans hE
  have hG : absDef_54 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := core_arithmetic_le_lem_6642
    (sum_le_lem_10 (sum_le_lem_10 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) (sum_le_lem_10 h_exp_le_hyp_114 hκ)) (convex_measure_eq_lem_5070 2)) hc) (by omega)
  replace hw : coreArithmeticDef_2932 N q d t ≤ 2 ^ (30 * z) := core_arithmetic_le_lem_6642
    (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) ha) he) (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) ha))
        (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 hg
    hy) (sum_le_lem_10 (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 8) hd) hN) (convex_measure_eq_lem_5070 8)))) (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) hN))
        (convex_measure_eq_lem_5070 4)) (by omega)
  exact core_arithmetic_le_lem_6642
    (core_arithmetic_le_lem_46 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10
        (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10
    (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 (sum_le_lem_10 hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (convex_measure_eq_lem_5070 10)) 8) (by omega)

theorem card_le_lem_706 : 1024 * (IsInfPlaceFinPlaceLogHeightMemPred N q d t u * (d + 1)) ≤ combinatoricsGraphDef N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem card_le_of_matrix_lem_2 (hN : 1 ≤ N) : Fintype.card (MatrixLinearNs966 N q d) * d ≤ 2 ^ 15 * combinatoricsGraphDef N q d t u ^ 3 := by
  have e : Fintype.card (MatrixLinearNs966 N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ IsArtinGaloisLtPred76 N q ^ 3 :=
    (core_arithmetic_le_lem_6642 (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * IsArtinGaloisLtPred76 N q ≤ combinatoricsGraphDef N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold IsInfPlaceFinPlaceLogHeightMemPred; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * IsArtinGaloisLtPred76 N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * IsArtinGaloisLtPred76 N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem core_arithmetic_le_lem_876 (hN : 1 ≤ N) : IsInfPlaceFinPlaceLogHeightMemPred N q d t u * 1024 ≤ combinatoricsGraphDef N q d t u * (coreArithmeticDef_1244 N q t + 1) ∧
    combinatoricsGraphDef N q d t u * (coreArithmeticDef_1244 N q t + 1) ≤ combinatoricsGraphDef N q d t u ^ 7 * (coreArithmeticDef_1244 N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      card_le_lem_706).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem witt_subspace_le_lem_258 (hN : 1 ≤ N) : (coreArithmeticDef_2280 coreArithmeticDef_850 (Fintype.card (MatrixLinearNs966 N q d) * d) (d + 1)
    (coreArithmeticDef_1244 N q t + 1)
    (MatrixLinearNs2016.wittSubspaceDef_782 (5 * polynomialRingsDef_92 N q d t u ^ 2)) +
        1) * MatrixLinearNs2016.wittSubspaceDef_782 (5 * polynomialRingsDef_92 N q d t u ^ 2) ≤
            2 ^ coreArithmeticDef_2146 N q d t u := by
  have h := core_arithmetic_le_lem_160 (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.abs_le_lem_2164
  have hP := card_le_lem_706 (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : IsInfPlaceFinPlaceLogHeightMemPred N q d t u ≤ IsInfPlaceFinPlaceLogHeightMemPred N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ IsInfPlaceFinPlaceLogHeightMemPred N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := core_arithmetic_le_lem_876 (q := q) (d := d) (t := t) (u := u) hN
  have hk := core_arithmetic_le_lem_6642 (b := 2 ^ 17 * (combinatoricsGraphDef N q d t u * (coreArithmeticDef_1244 N q t + 1)))
    (core_arithmetic_le_lem_5690 (by omega) (core_arithmetic_le_lem_110 (show 5 ≤ 2 ^ 3 by norm_num) (core_arithmetic_le_lem_46 (h.core_arithmetic_le_lem_104 hP).1 2))) (by omega)
  have hB := core_arithmetic_le_lem_6270 (s := d + 1) (by omega) (by omega) (card_le_of_matrix_lem_2 hN) (Nat.succ_pos _)
    (core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hB) hk) ?_
  rw [coreArithmeticDef_2146, mul_assoc (_ ^ 7), ← pow_succ]
  generalize combinatoricsGraphDef N q d t u ^ 7 * (coreArithmeticDef_1244 N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem core_arithmetic_le_lem_2516 {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    coreArithmeticDef_2146 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : kappa6 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 8 ≤ 2 ^ 3 by norm_num) (core_arithmetic_eq_zero_lem_2 hR)) hN)
    unfold kappa6
    omega
  have hρ := convex_measure_eq_lem_5070 (n + R + 1)
  have hb' := hb.trans (core_arithmetic_le_lem_46 hρ 2)
  have ht' := ht.trans (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 4) hρ) (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 n) 2) ht₀))
  have hl := log (x := kappa9 N (R ^ n) t') (core_arithmetic_le_lem_110
      (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (show 16 ≤ 2 ^ 4 by norm_num) hN) (sum_le_lem_10 (sum_le_lem_10 hb'
    (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) (sum_le_lem_10 (sum_le_lem_10 hN (core_arithmetic_le_lem_110 (core_arithmetic_eq_zero_lem_2 hb') hN)) hb'))) (convex_measure_eq_lem_5070 4))) ht')
  have hu' := log (core_arithmetic_eq_zero_lem_2 (hu.trans (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110
      (core_arithmetic_le_lem_110 (core_arithmetic_le_lem_110 (convex_measure_eq_lem_5070 2) hR) (core_arithmetic_le_lem_46 (convex_measure_eq_lem_5070 n) 2)) hρ) ht₀)))
  have hY : IsArtinGaloisLtPred76 N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := core_arithmetic_le_lem_6642 (core_arithmetic_le_lem_46 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (core_arithmetic_eq_zero_lem_2 hR)
  have hd' := log hd
  have h_norm_hyp_54 : n ≤ n + R + 1 := by omega
  rw [coreArithmeticDef_2146, combinatoricsGraphDef, IsInfPlaceFinPlaceLogHeightMemPred, core_arithmetic_le_lem_2780 h₁, coreArithmeticDef_2898]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : IsArtinGaloisLtPred76 N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (IsArtinGaloisLtPred76 _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
