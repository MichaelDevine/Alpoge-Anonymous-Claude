module
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureMatrixFilterLe7
import Proofs.General.AuxModule21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs4796
open aux_sym_279 aux_sym_10033 AuxStruct26.Sub
variable {A : aux_sym_279} (d : AuxNs273 A) {p : ℤ × ℤ}

theorem aux_le_lem_10627 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem log_eq_lem_105 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem aux_lem_29607 (p : ℤ × ℤ) (j : ℕ) :
    matrixDef_16 (aux_sym_8762 (aux_sym_154 p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [aux_sym_8762, aux_sym_154, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem aux_le_lem_4700 (ν : AuxNs3 A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.AuxNs457 S) :
    d.logSumDef_23 ν (aux_sym_4418 (auxDef_4167 p.2 (-p.1) e) S) ≤ d.logSumDef_23 ν S - aux_sym_3844.aux_sym_6360 S * ht p + 2 * aux_sym_9945 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_64 h.symm.neg_right e
  have split := d.eq_of_matrix_lem_818 ν hs hS
  have low := d.aux_le_lem_62 hS h
  rw [← Int.cast_neg, ← aux_eq_lem_938, d.eq_of_matrix_lem_790 hS] at low
  linarith

theorem aux_le_lem_8454 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.AuxNs457 S) :
    d.aux_sym_10069 S (aux_sym_8762 p (j + 1)) ≤ j * ht p * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) + 2 * aux_sym_9945 (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast aux_le_lem_10627 h) _
  have up := d.log_card_le_of_matrix_lem_17 hS pos (aux_lem_29607 p j)
  rw [← aux_eq_lem_2212, d.eq_of_matrix_lem_790 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toAuxStruct14 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem aux_lem_7694 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : matrixDef_16 (toAuxStruct14 s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toAuxStruct14]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem aux_le_lem_4965 {z : A.M.F} {R : ℕ} (hz : AuxNs2652 z R) (s : ℚ) (e : ℕ) :
    (aux_sym_3244 fun j : Fin e => z.step (R - j)).map (toAuxStruct14 s R e) ≤ auxDef_3996 z R := by
  refine AuxStruct26.Sub.aux_iff_lem_969.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  rw [aux_sym_10033.aux_iff_lem_857] at hx
  refine (aux_sym_10033.aux_iff_lem_857 _ _).2 fun i => aux_sym_9938 fun j => ?_
  simp only [toAuxStruct14]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact AuxStruct26.Sub.aux_lem_554 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem aux_lem_22631 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : aux_sym_8762 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (matrixDef_321 (b / a) R * toAuxStruct14 (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [aux_sym_8762, Matrix.smul_apply, Matrix.mul_apply, matrixDef_321, toAuxStruct14, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem log_le_lem_218 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.AuxNs1526 z)
    (hz : AuxNs2652 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.AuxNs457 S)
    (le : S ≤ aux_sym_3244 fun i : Fin (j + 1) => z.step (R - i)) :
    d.aux_sym_10069 S (aux_sym_8762 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) +
      d.aux_decl_785 (auxDef_3996 z R) (matrixDef_321 (p.2 / p.1) R) (aux_sym_4418 (aux_sym_8762 p (j + 1)) S) + 3 * aux_sym_9945 (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have aux_sym_3389 : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 aux_sym_3389), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ (div_ne_zero a0 aux_sym_3389))
  have up := d.log_card_le_of_matrix_lem_7 (t := matrixDef_321 ((p.2 : ℚ) / p.1) R) (t' := aux_sym_8762 (aux_sym_154 p) (j + 1)) (aux_lem_21374 fin R)
    hS q0 (aux_lem_7694 small R (j + 1)) ((AuxStruct26.Sub.aux_lem_91 _ le).trans (aux_le_lem_4965 hz _ _))
    (by rw [show aux_sym_154 p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, aux_lem_22631 a0 aux_sym_3389, sub_self, AuxStruct26.Sub.matrix_eq_lem]; exact le_top)
  rw [← aux_eq_lem_2212, d.eq_of_matrix_lem_790 hS, Fintype.card_fin, Fintype.card_fin] at up
  have aux_sym_5417 : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have aux_sym_8407 : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [log_eq_lem_105 h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ aux_sym_8407) (pow_ne_zero _ (div_ne_zero a1 aux_sym_8407)),
      Real.log_pow, Real.log_pow, Real.log_div a1 aux_sym_8407, Real.log_div aux_sym_8407 a1]
    ring
  rw [aux_sym_5417] at up
  linarith

theorem aux_le_lem_5238 {k : ℕ} (E : AuxNs3693 A k) {v : Fin k} (h : E.aux_sym_9587 v = 1) (e : ℕ) :
    E.aux_decl_973 e ≤ aux_sym_3244 fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, aux_sym_9362, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_78]

theorem aux_le_lem_7763 (R : ℕ) : (2 * R : ℕ) * (5 * aux_sym_9945 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [aux_sym_9945]
  have aux_sym_6736 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have aux_sym_7933 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h_step_43083 : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have aux_sym_1764 : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul aux_sym_6736 aux_sym_6736 zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [aux_sym_9945]
  push_cast at h_step_43083 aux_sym_1764 ⊢
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_1764 (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) aux_sym_7933]

end AuxNs4796
end aux_sym_4249
