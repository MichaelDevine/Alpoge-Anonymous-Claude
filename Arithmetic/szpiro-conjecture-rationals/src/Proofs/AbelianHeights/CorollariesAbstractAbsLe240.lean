module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter Topology

section Abstract

variable {G : Type*} [AddCommGroup G]

private lemma abs_le_lem_240 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    |h (2 • P) - 4 * h P| ≤ C := by
  have key := hC P P
  rw [sub_self, h0, ← two_smul ℕ P] at key
  have e : h (2 • P) - 4 * h P = h (2 • P) + 0 - 2 * (h P + h P) := by ring
  rwa [e]

private lemma abelian_heights_le_of_abs_lem_10 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G)
    (m : ℕ) : dist (h ((2 ^ m) • P) / 4 ^ m) (h ((2 ^ (m + 1)) • P) / 4 ^ (m + 1)) ≤
      C / 4 * (1 / 4) ^ m := by
  have key := abs_le_lem_240 h C hC h0 ((2 ^ m) • P)
  rw [← mul_smul, ← pow_succ'] at key
  rw [dist_comm, Real.dist_eq]
  have e : h ((2 ^ (m + 1)) • P) / 4 ^ (m + 1) - h ((2 ^ m) • P) / 4 ^ m
      = (h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)) * ((1 / 4) ^ m / 4) := by
    rw [pow_succ, one_div_pow]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 4) ^ m / 4 by positivity)]
  calc |h ((2 ^ (m + 1)) • P) - 4 * h ((2 ^ m) • P)| * ((1 / 4) ^ m / 4)
      ≤ C * ((1 / 4) ^ m / 4) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = C / 4 * (1 / 4) ^ m := by ring

private lemma tendsto_eq_of_abs_lem_10 (h : G → ℝ) (C : ℝ)
    (hC : ∀ P Q, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C) (h0 : h 0 = 0) (P : G) :
    Tendsto (fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m) atTop
      (𝓝 (limUnder atTop fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m)) := by
  have hc : CauchySeq (fun m : ℕ => h ((2 ^ m) • P) / 4 ^ m) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) (abelian_heights_le_of_abs_lem_10 h C hC h0 P)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

end Abstract

private lemma abelian_heights_prop_lem_428 {W : WeierstrassCurve ℚ} (hW : W.Δ ≠ 0) :
    W.toAffine.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr hW⟩

private lemma abelian_heights_eq_zero_lem_46 (W : WeierstrassCurve ℚ) :
    (0 : W.toAffine.Point).naiveHeight = 0 := by
  simp [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁,
    WeierstrassCurve.Affine.Point.xRep_zero]

private lemma abs_eq_lem_648 (W : WeierstrassCurve ℚ) (x y : ℚ)
    (h : W.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den) := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight₁]
  simp only [WeierstrassCurve.Affine.Point.xRep, Matrix.cons_val_zero]
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

theorem abelian_heights_eq_lem_192 : IsTendstoAbsNeZeroPred := by
  intro W hW
  have := abelian_heights_prop_lem_428 hW
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
  refine ⟨?_, fun P => ?_, fun x y h => abs_eq_lem_648 W x y h⟩
  · have := WeierstrassCurve.Affine.finite_torsion (W := W.toAffine)
    exact Nat.card_pos
  · exact tendsto_eq_of_abs_lem_10 _ C hC (abelian_heights_eq_zero_lem_46 W) P

end Corollaries
