module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial
public import Proofs.PolynomialRings.BinaryValuesPolyEq2
public import Proofs.PolynomialRings.BinaryValuesPolyEqMvpoly
public import Proofs.CoreArithmetic.BinaryValuesNatDegAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs826
open MvPolynomial
open scoped Polynomial

theorem abs_le_lem_1596 (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (h_mem_hyp_4320 : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have h_tendsto_hyp_40 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at h_mem_hyp_4320; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left h_tendsto_hyp_40 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem polynomial_rings_le_lem_884 (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem abs_le_lem_1134 (k : ℕ) (ε ε₀ h_eq_hyp_9298 h_eq_hyp_5504 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (h_le_hyp_5722 : 0 ≤ h_eq_hyp_9298) (h_le_hyp_2836 : 0 ≤ h_eq_hyp_5504) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ h_eq_hyp_5504 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ h_eq_hyp_9298 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ h_eq_hyp_9298 * h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (h_eq_hyp_5504 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow h_le_hyp_2836 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ h_eq_hyp_9298 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ h_eq_hyp_9298 * (h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = h_eq_hyp_9298 * h_eq_hyp_5504 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem abs_sum_le_lem_96 (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have h_le_hyp_7018 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) h_le_hyp_7018)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem polynomial_rings_le_of_abs_lem_6 (i k : ℕ) (e₂ M val_fld_1698 h_eq_hyp_9298 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (h_le_hyp_14860 : 0 ≤ val_fld_1698)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ h_eq_hyp_9298 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (val_fld_1698 * y * w) ^ i * V * (1 + val_fld_1698 * y * w * |s|) ^ (2 * k)) :
    y ≤ M * val_fld_1698 ^ i * (1 + val_fld_1698 * h_eq_hyp_9298) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have h_le_hyp_5376 : 1 ≤ w ^ k := one_le_pow₀ hw
  have IsConvexMeasureExistsPred82 : 1 + val_fld_1698 * y * w * |s| ≤ (1 + val_fld_1698 * h_eq_hyp_9298) * w ^ k * (1 + V) := by
    have : val_fld_1698 * y * w * |s| ≤ val_fld_1698 * h_eq_hyp_9298 * w ^ k * (1 + V) := by
      calc val_fld_1698 * y * w * |s| = val_fld_1698 * w * (|s| * y) := by ring
        _ ≤ val_fld_1698 * w * (h_eq_hyp_9298 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = val_fld_1698 * h_eq_hyp_9298 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = val_fld_1698 * h_eq_hyp_9298 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul h_le_hyp_5376 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have h_diff_hyp : 0 ≤ 1 + val_fld_1698 * y * w * |s| := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : (1 + val_fld_1698 * y * w * |s|) ^ (2 * k) ≤
      (1 + val_fld_1698 * h_eq_hyp_9298) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + val_fld_1698 * y * w * |s|) ^ (2 * k) ≤ ((1 + val_fld_1698 * h_eq_hyp_9298) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * val_fld_1698 ^ i * (1 + val_fld_1698 * h_eq_hyp_9298) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (val_fld_1698 * y * w) ^ i * V * (1 + val_fld_1698 * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (val_fld_1698 * y * w) ^ i * (1 + V) *
          ((1 + val_fld_1698 * h_eq_hyp_9298) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end PolynomialRingsNs826

open MvPolynomial PolynomialRingsNs826 in
theorem polynomial_rings_eq_lem_3186 : IsPolynomialRingsEqPred1458 := by
  intro h_step_hyp_44430 f k a b ε hk hε h_eq_hyp_1094
  obtain ⟨F, a', b', h_le_hyp_15296, h_mem_hyp_1680, hsupp, ⟨mk, h_step_hyp_41268, h_eq_hyp_7102, h_step_hyp_51912⟩, ⟨polynomial_rings_eq_lem, h_step_hyp_55300, hmi⟩⟩ := h_eq_hyp_1094
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have hpj : (coreArithmeticDef_2130 F (polynomial_rings_eq_lem 0)).coeff (polynomial_rings_eq_lem 1) = F.coeff polynomial_rings_eq_lem := coeff_eq_of_mvpoly_poly_lem_38 F polynomial_rings_eq_lem
  have h_coeff_ne_zero_hyp_8 : F.coeff polynomial_rings_eq_lem ≠ 0 := mem_support_iff.1 h_step_hyp_55300
  have hp0 : coreArithmeticDef_2130 F (polynomial_rings_eq_lem 0) ≠ 0 := fun h => h_coeff_ne_zero_hyp_8 (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : polynomial_rings_eq_lem 1 ≤ (coreArithmeticDef_2130 F (polynomial_rings_eq_lem 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact h_coeff_ne_zero_hyp_8)
  obtain ⟨e₀, R₀, he₀, hR₀, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := nat_deg_abs_le_lem_10 _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := polynomial_rings_eq_lem 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with h_step_hyp_20502
  have h_le_hyp_14672 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h_le_hyp_9418 : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have h_le_hyp_14934 : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have h_step_hyp_16644 : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, h_card_hyp_78⟩ := h_step_hyp_44430 f ε₀ hε₀
  set δ := a' - a with h_step_hyp_59250
  have prop_fld_1244 : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 h_le_hyp_15296)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set val_fld_1698 := C₀ * K₁ * K₃ with h_le_hyp_14860
  set h_step_hyp_32378 := 1 + κ + |b| + |δ| + |b'| with h_le_hyp_3006
  set γ := F.coeff mk with hγ
  have h_le_hyp_8336 : γ ≠ 0 := mem_support_iff.1 h_step_hyp_41268
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set SmoothHypersurfaces := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with h_mem_hyp_232
  set G := SmoothHypersurfaces * h_step_hyp_32378 ^ (k - 1) with hG
  set h_eq_hyp_9298 := 2 * (val_fld_1698 ^ (k - 1) + G) / e₁ with h_le_hyp_5722
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set h_eq_hyp_5504 := M * val_fld_1698 ^ i * (1 + val_fld_1698 * h_eq_hyp_9298) ^ (2 * k) / e₂ with h_le_hyp_2836
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have h_le_hyp_5262 : 0 < κ := by positivity
  have h_le_hyp_894 : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have polyCoeffSumDef_2 : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have h_le_hyp_7030 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 h_le_hyp_8336)) (pow_pos (div_pos prop_fld_1244 four_pos) k)
  have h_eq_hyp_3684 : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos prop_fld_1244 four_pos) _)
  have h_le_hyp_4284 : 0 ≤ C₀ := by linarith
  have h_le_hyp_4140 : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have h_le_hyp_6274 : 0 ≤ val_fld_1698 := mul_nonneg (mul_nonneg h_le_hyp_4284 (by linarith)) h_le_hyp_4140
  have h_le_hyp_10220 : 1 ≤ h_step_hyp_32378 := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have h_le_hyp_6504 : 0 ≤ SmoothHypersurfaces := Finset.sum_nonneg fun m _ => by positivity
  have h_ne_zero_hyp_1506 : 0 ≤ G := mul_nonneg h_le_hyp_6504 (pow_nonneg (by linarith) _)
  have h_le_hyp_11500 : 0 ≤ h_eq_hyp_9298 := div_nonneg (by have := pow_nonneg h_le_hyp_6274 (k - 1); linarith) h_le_hyp_7030.le
  have prop_fld_1538 : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have h_le_hyp_13878 : 0 ≤ h_eq_hyp_5504 := div_nonneg (mul_nonneg (mul_nonneg prop_fld_1538 (pow_nonneg h_le_hyp_6274 _))
    (pow_nonneg (by have := mul_nonneg h_le_hyp_6274 h_le_hyp_11500; linarith) _)) h_eq_hyp_3684.le
  clear_value c h_eq_hyp_5504 e₂ M h_eq_hyp_9298 G SmoothHypersurfaces e₁ γ h_step_hyp_32378 val_fld_1698 K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (h_eq_hyp_5504 ^ 2) (h_eq_hyp_9298 * (h_eq_hyp_5504 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, h_le_hyp_5262, by linarith, ?_⟩
  intro z hz h_step_hyp_24646
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at matrix_linear_eq_lem_13028 hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have h_mem_hyp_4320 : 2 * G / e₁ ≤ y := polyCoeffSumDef_2.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := matrix_linear_eq_lem_13028
  have h_norm_le_hyp_138 : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (poly_eq_lem_2 x y α β) (map (algebraMap ℚ ℝ) f) with h_step_hyp_7710
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [h_step_hyp_7710, h_mem_hyp_1680, hα, hβ, hs, ht]; exact poly_eq_of_mvpoly_lem_50 a a' b b' x y h_le_hyp_15296 F
  have log_height_finrank_log_le_lem_8 : matrix_linear_le_lem_4 z ≤ K₁ * y := by
    have : matrix_linear_le_lem_4 z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; positivity
  have h_le_hyp_10572 : matrix_linear_le_lem_4 z ^ ε₀ ≤ K₁ * w := by
    calc matrix_linear_le_lem_4 z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow h_step_hyp_51544 log_height_finrank_log_le_lem_8 hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_894 h_le_hyp_9418
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have val_fld_2864 : 0 ≤ C₀ * matrix_linear_le_lem_4 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * matrix_linear_le_lem_4 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ val_fld_1698 * y * w := by
    calc C₀ * matrix_linear_le_lem_4 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = val_fld_1698 * y * w := by rw [h_le_hyp_14860]; ring
  have h_step_hyp_40776 : ∀ n, |φ.coeff n| ≤ (val_fld_1698 * y * w) ^ n * V := fun n => by
    refine (coeff_abs_le_of_mvpoly_poly_lem_4 x y α β (C₀ * matrix_linear_le_lem_4 z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, deriv_eq_lem_322, hV]; exact h_card_hyp_78 z h_step_hyp_24646 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ val_fld_2864 hT n) hV0
  have artin_galois_le_lem_914 : |s| ≤ h_step_hyp_32378 * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [h_le_hyp_3006]; linarith
  have h_step_hyp_30588 : x - a * y - δ * y - b' = t := by rw [h_step_hyp_59250, ht]; ring
  have val_iff_lem_104 : |t| ≤ h_step_hyp_32378 * y := by
    rw [← h_step_hyp_30588]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [h_le_hyp_3006]; linarith
  have artin_galois_le_lem_3772 : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← h_step_hyp_30588]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ prop_fld_1244] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ h_step_hyp_32378 * y := one_le_mul_of_one_le_of_one_le h_le_hyp_10220 hy1
  have hlead := poly_supp_le_of_mvpoly_lem F k schemes_curves_mem_lem_272 hsupp mk h_eq_hyp_7102 h_step_hyp_51912 s t (h_step_hyp_32378 * y) hR1 artin_galois_le_lem_914 val_iff_lem_104
  rw [← hφ, ← hγ, ← h_mem_hyp_232] at hlead
  have h_abs_le_hyp_138 : e₁ * |s| * y ^ k ≤ val_fld_1698 ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + SmoothHypersurfaces * (h_step_hyp_32378 * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (val_fld_1698 * y * w) ^ (k - 1) * V + SmoothHypersurfaces * (h_step_hyp_32378 * y) ^ (k - 1) * (1 + |s|) := by
          linarith [h_step_hyp_40776 (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have h_eq_hyp_5526 := abs_le_lem_1596 k e₁ (val_fld_1698 ^ (k - 1)) G y w V s h_le_hyp_7030 (pow_nonneg h_le_hyp_6274 _) h_ne_zero_hyp_1506
    hy1 h_mem_hyp_4320 hw1 hV0 h_abs_le_hyp_138 schemes_curves_mem_lem_272
  rw [← h_le_hyp_5722] at h_eq_hyp_5526
  have h_eq_hyp_1036 := poly_coeff_mem_of_mvpoly_lem_2 F s t i (2 * k) hD
  rw [← hφ] at h_eq_hyp_1036
  have hsum := abs_sum_le_lem_96 (2 * k) i (fun n => φ.coeff n) (val_fld_1698 * y * w) V s
    (mul_nonneg (mul_nonneg h_le_hyp_6274 (by linarith)) (by linarith)) h_step_hyp_40776
  rw [← h_eq_hyp_1036, ← hM] at hsum
  have h_norm_le_hyp_128 : R₀ ≤ |t| := by
    rw [div_le_iff₀ prop_fld_1244] at hyR
    linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ |t| := hR₀.trans h_norm_le_hyp_128
  have IsPolyCoeffNatDegLePred6 : i + 1 ≤ (coreArithmeticDef_2130 F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (coreArithmeticDef_2130 F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (coreArithmeticDef_2130 F i).natDegree := by gcongr
  have h_lt_hyp_2028 := polynomial_rings_le_of_abs_lem_6 i k e₂ M val_fld_1698 h_eq_hyp_9298 y w V s h_eq_hyp_3684 prop_fld_1538 h_le_hyp_6274 hy1 hw1 hV0 schemes_curves_mem_lem_272 h_eq_hyp_5526
    (h3.trans ((polynomial_rings_le_of_mvpoly_poly_lem_152 t h_norm_le_hyp_128).trans hsum))
  rw [← h_le_hyp_2836, ← hL, hw] at h_lt_hyp_2028
  rw [hw] at h_eq_hyp_5526
  have hyV := polynomial_rings_le_lem_884 k L ε₀ h_eq_hyp_5504 y V h_le_hyp_14934 h_le_hyp_13878 hy1 hV0 h_lt_hyp_2028
  have h_card_supp_le_hyp :=
    abs_le_lem_1134 k ε ε₀ h_eq_hyp_9298 (h_eq_hyp_5504 ^ 2) y V s hε₀ h_step_hyp_16644 h_le_hyp_11500 (by positivity) hy1 hV0 hyV h_eq_hyp_5526
  have h_le_hyp_2962 : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_le_hyp_2962),
    h_card_supp_le_hyp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end Arithmetic2.Deduction.BinaryValues
