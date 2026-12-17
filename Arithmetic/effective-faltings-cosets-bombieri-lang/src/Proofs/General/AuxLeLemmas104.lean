module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_le_lem_8894 (h : auxDef_6523) (x y : ℤ) :
    auxDef_4907 (x * y) ≤ auxDef_4907 x * auxDef_4907 y := by
  unfold auxDef_4907
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem aux_le_lem_8967 (h : auxDef_6523) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    auxDef_4907 x ≤ auxDef_4907 y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem aux_le_lem_9872 (h : auxDef_6523) {x : ℤ} (hx : x ≠ 0) : auxDef_4907 x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem aux_le_lem_10514 (h : auxDef_6523) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    auxDef_4907 ((a : ℤ) ^ n) ≤ a := by
  unfold auxDef_4907
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem aux_lem_3645 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem aux_lem_25345 : auxDef_3627 := by
  intro h_step_3470 ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have aux_sym_5406 : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) aux_sym_5406 hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have aux_sym_8786 : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have h_step_982 : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : auxDef_4907 ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * auxDef_4907 ((a : ℤ) ^ n + b) := by
    refine (aux_le_lem_8894 h_step_3470 _ _).trans (Nat.mul_le_mul ((aux_le_lem_8894 h_step_3470 _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (aux_le_lem_8967 h_step_3470 (aux_lem_3645 hga) aux_sym_5406).trans (aux_le_lem_10514 h_step_3470 (by omega) n)
    · refine (aux_le_lem_9872 h_step_3470 ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (aux_lem_3645 hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (aux_le_lem_8967 h_step_3470 (aux_lem_3645 aux_sym_8786) hc).trans_eq ?_
      simp only [auxDef_4907, c, Int.natAbs_neg]
  have h_step_25814 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← h_step_25814]; exact_mod_cast h_step_982
  have hR' : (auxDef_4907 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * auxDef_4907 ((a : ℤ) ^ n + b) := by
    rw [← h_step_25814]; exact_mod_cast hR
  have h_step_30515 : 0 < K := by
    by_contra hK0
    have : K * g * (auxDef_4907 ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end AuxNs3019
