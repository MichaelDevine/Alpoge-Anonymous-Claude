import Proofs.Topology.ZmodFilterDistDefs3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582.AuxNs1686.AuxNs3910
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

theorem aux_le_lem_3548 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤
    2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have aux_sym_7858 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem aux_lem_3709 : auxDef_5859 := by
  intro A d n W
  have hB := W.aux_sym_9862
  have h_step_24029 : (20 : ℝ) ≤ W.t := by
    have h := hB.fld_360.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have aux_sym_8407 : 1 ≤ W.b := by have := hB.fld_723; omega
  have hη : aux_sym_36 W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have h_step_17105 : 0 < aux_sym_36 W.t := by rw [hη]; positivity
  have h_step_46791 : aux_sym_36 W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have h_step_35216 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have h_step_31139 : aux_sym_36 W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left h_step_35216 h_step_17105.le]
  have h_step_1959 : aux_sym_36 W.t < 1 / 4 := by linarith
  have h_step_48255 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) aux_sym_8407
    rw [pow_one] at this
    linarith
  have h_step_36252 : 0 < W.t ^ W.b := by linarith
  have hs := sum_le_lem_276 (θ := 1 / 2) (η := aux_sym_36 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_step_17105 h_step_1959 h_step_36252
  have hmem := aux_le_lem_2175 (θ := 1 / 2) (η := aux_sym_36 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_step_17105 h_step_1959 h_step_36252
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := AuxNs4096.AuxNs3623.sum_le_lem_170 h_step_17105 h_step_1959 hΛ
  have hk : aux_sym_10288 W.t W.Λ = ∑ l ∈ aux_sym_8493 (1 / 2) (aux_sym_36 W.t) (W.t ^ W.b),
      aux_sym_1256.lo (aux_sym_36 W.t) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 W.t) := rfl
  have h_step_723 : AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ = AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t)
      (aux_sym_8493 (1 / 2) (aux_sym_36 W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : aux_sym_10288 W.t W.Λ ≤ AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ∧
      AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ≤ (1 + aux_sym_36 W.t) ^ 2 * aux_sym_10288 W.t W.Λ := hX
  have h_step_3862 : W.t ^ W.b ≤ ((aux_sym_7722 W.b W.t : ℕ) : ℝ) := aux_le_lem_9632
  have h_step_38008 : ((aux_sym_7722 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one h_step_36252.le
  set L := W.t ^ W.b with hL
  set K := aux_sym_10288 W.t W.Λ with hK
  set X := AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ with h_step_47152
  set η := aux_sym_36 W.t with h_step_55017
  set lam := ((aux_sym_7722 W.b W.t : ℕ) : ℝ) with aux_sym_6910
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h_step_10216 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h_step_48272 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h_step_47112 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have aux_sym_1964 : 0 ≤ lam := by positivity
  have h_step_13927 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have aux_sym_4915 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right aux_sym_4915 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h_step_47112 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (aux_le_lem_3548 h_step_17105.le h_step_31139) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h_step_3862 h_step_3862 h_step_36252.le aux_sym_1964
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) =
        (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end aux_sym_5167.E.AuxNs5582.AuxNs1686.AuxNs3910
