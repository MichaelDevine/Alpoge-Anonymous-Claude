module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_lem_13258 {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have aux_sym_6589 : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu aux_sym_6589
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have h_step_26636 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [h_step_26636]
  exact dvd_add (dvd_add (hu.mul_right _) (aux_sym_6589.mul_right _)) (hw.mul_right _)

private theorem aux_le_lem_8894 (h : auxDef_6523) (x y : ℤ) :
    auxDef_4907 (x * y) ≤ auxDef_4907 x * auxDef_4907 y := by
  unfold auxDef_4907
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem aux_lem_3645 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem aux_le_lem_1389 (h_step_27684 : auxDef_6201) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : auxDef_3499 k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (auxDef_4907 x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have aux_sym_5406 : ((auxDef_4907 x : ℝ)) ^ k ≤ M := by
    calc (auxDef_4907 x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast h_step_27684 k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (auxDef_4907 x : ℝ) = ((auxDef_4907 x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem aux_lem_14387 : auxDef_5182 := by
  intro h_step_3470 h_step_27684 ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu aux_sym_6589 hw heq
  have aux_sym_3246 := h0
  simp only [mul_ne_zero_iff] at aux_sym_3246
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, aux_sym_10642⟩, hw0⟩ := aux_sym_3246
  have h_step_26636 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB aux_sym_10642) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with h_step_20107
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [h_step_20107, abs_neg]
  rw [hmax] at key
  have h_step_21015 : (g : ℤ) ∣ A * B * C := aux_lem_13258 hgcd heq
  have h_step_40088 : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr h_step_26636) (Int.natAbs_dvd_natAbs.mpr h_step_21015)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs h_step_26636
    simp only [hX]
    exact_mod_cast h
  have h_step_25400 : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have h_step_12914 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_43837 : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have aux_sym_7333 : 0 < M := lt_of_lt_of_le (by simpa using hu0) h_step_25400
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have aux_sym_8786 : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have h_step_11261 : auxDef_4907 (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * auxDef_4907 u * auxDef_4907 v * auxDef_4907 w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (aux_lem_3645 hga) (aux_lem_3645 hgb)) (aux_lem_3645 aux_sym_8786)
    calc _ ≤ auxDef_4907 (A * B * C * u * v * w) :=
          h_step_3470.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ auxDef_4907 (A * B * C) * auxDef_4907 u * auxDef_4907 v * auxDef_4907 w :=
          (aux_le_lem_8894 h_step_3470 _ _).trans (Nat.mul_le_mul_right _ ((aux_le_lem_8894 h_step_3470 _ _).trans
            (Nat.mul_le_mul_right _ (aux_le_lem_8894 h_step_3470 _ _))))
      _ ≤ (A * B * C).natAbs * auxDef_4907 u * auxDef_4907 v * auxDef_4907 w := by
          gcongr
          exact h_step_3470.2.2.1 _ (Int.natAbs_pos.mpr h_step_26636)
  set R : ℝ := (auxDef_4907 (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with h_step_40938
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * auxDef_4907 u * auxDef_4907 v * auxDef_4907 w := by
          rw [h_step_40938]
          exact_mod_cast h_step_11261
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact aux_le_lem_1389 h_step_27684 hp hu h_step_25400
          · exact aux_le_lem_1389 h_step_27684 hq aux_sym_6589 h_step_12914
          · exact aux_le_lem_1389 h_step_27684 hr hw h_step_43837
      _ = X * M ^ S := by rw [hS, Real.rpow_add aux_sym_7333, Real.rpow_add aux_sym_7333]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have h_step_26370 : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul aux_sym_7333.le]
  have h_step_35219 : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub aux_sym_7333, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos aux_sym_7333 _)]
  exact h_step_35219

end AuxNs3019
