module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

public section

namespace AuxNs3019

private lemma aux_lt_lem_1233 (δ : ℝ) (hδ : 0 < δ) :
    0 < δ / (12 + 5 * δ) ∧ δ / (12 + 5 * δ) < 1 / 5 := by
  have h : 0 < 12 + 5 * δ := by linarith
  refine ⟨div_pos hδ h, ?_⟩
  rw [div_lt_div_iff₀ h (by norm_num)]
  linarith

private lemma aux_lem_9443 (δ : ℝ) (hδ : 0 < δ) :
    (1 + δ / (12 + 5 * δ)) * ((1 - 5 * (δ / (12 + 5 * δ))) / 2)⁻¹ = 2 + δ := by
  have h : (12 + 5 * δ) ≠ 0 := by linarith
  field_simp
  ring

private lemma aux_le_lem_10576 (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma aux_le_lem_8793 (ε K : ℝ) (hε : ε < 1 / 5) (hK : auxDef_11964 ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (aux_le_lem_10576 x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

theorem aux_lem_2686 : auxDef_7166 := by
  intro aux_sym_3246 δ hδ
  obtain ⟨hε0, aux_sym_3785⟩ := aux_lt_lem_1233 δ hδ
  set ε := δ / (12 + 5 * δ) with hε
  obtain ⟨K, hK⟩ := aux_sym_3246 ε hε0 aux_sym_3785
  set a := (1 - 5 * ε) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨K ^ a⁻¹, fun x y hxy => ?_⟩
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have aux_sym_6142 : 0 < k := by
    rw [hk, abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact hxy
  have h_step_7688 : |(x : ℝ)| ^ a ≤ K * k ^ (1 + ε) := aux_le_lem_8793 ε K aux_sym_3785 hK x y hxy
  have hkp : 0 < k ^ (1 + ε) := Real.rpow_pos_of_pos aux_sym_6142 _
  have hK0 : 0 ≤ K := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : K * k ^ (1 + ε) < 0 := mul_neg_of_neg_of_pos hneg hkp
    linarith [Real.rpow_nonneg (abs_nonneg (x : ℝ)) a]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h_step_7688 (inv_nonneg.mpr ha0.le)
    _ = K ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 hkp.le, ← Real.rpow_mul aux_sym_6142.le]
    _ = K ^ a⁻¹ * k ^ (2 + δ) := by
        rw [ha, hε, aux_lem_9443 δ hδ]

end AuxNs3019
