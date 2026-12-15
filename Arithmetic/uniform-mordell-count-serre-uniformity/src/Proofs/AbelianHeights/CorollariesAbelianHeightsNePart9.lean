module
public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

theorem abelian_heights_ne_zero_lem_174 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    norm_num [abelianHeightsDef_358, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem abelian_heights_eq_lem_3064 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv (abelianHeightsDef_358 j₀ (0 : K)) = j₀ := by
  rcases hj with rfl | rfl <;>
    norm_num [jInv, abelianHeightsDef_358, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem abelian_heights_ne_zero_lem_382 [CharZero K] {j₀ : ℤ} (hj : j₀ = 1728) :
    (abelianHeightsDef_358 j₀ (0 : K)).c₄ ≠ 0 := by
  subst hj
  norm_num [abelianHeightsDef_358, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem abelian_heights_ne_zero_lem_140 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0) :
    (abelianHeightsDef_358 j₀ (0 : K)).c₆ ≠ 0 := by
  subst hj
  norm_num [abelianHeightsDef_358, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]

theorem abelian_heights_prop_lem_348 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (ζ : Kˣ)
    (h4 : j₀ = 1728 → (ζ : K) ^ 4 = 1) (core_arithmetic_eq_lem_23628 : j₀ = 0 → (ζ : K) ^ 6 = 1) :
    ({ u := ζ, r := 0, s := 0, t := 0 } : VariableChange K) • abelianHeightsDef_358 j₀ (0 : K) =
      abelianHeightsDef_358 j₀ 0 := by
  rcases hj with rfl | rfl
  · rw [variableChange_def]
    simp only [abelianHeightsDef_358]
    norm_num [core_arithmetic_eq_lem_23628 rfl]
  · rw [variableChange_def]
    simp only [abelianHeightsDef_358]
    norm_num [h4 rfl]

private noncomputable def IsAbelianHeightsLtPred24 (k : ℕ) : K⟦X⟧ := mk fun n => if k ∣ n then 1 else 0

private theorem abelian_heights_prop_lem_646 (k : ℕ) (hk : 0 < k) :
    IsAbelianHeightsLtPred24 (K := K) k * (1 - X ^ k) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', IsAbelianHeightsLtPred24, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.mpr hk]
  · have hn' : n ≠ 0 := hn.ne'
    simp only [hn', ↓reduceIte, coeff_mk]
    by_cases matrix_linear_eq_lem_14132 : k ≤ n
    · have hiff : k ∣ n - k ↔ k ∣ n := by
        constructor
        · intro h
          have h' := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel matrix_linear_eq_lem_14132] at h'
        · intro h
          exact Nat.dvd_sub h (dvd_refl k)
      simp [matrix_linear_eq_lem_14132, hiff]
    · have hd : ¬ k ∣ n := fun h => matrix_linear_eq_lem_14132 (Nat.le_of_dvd hn h)
      simp [matrix_linear_eq_lem_14132, hd]

theorem coeff_eq_lem_942 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ U : K⟦X⟧, jInv (abelianHeightsDef_358 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀ =
        HahnSeries.ofPowerSeries ℤ K (X ^ (if j₀ = 1728 then 2 else 3) * U) ∧
      constantCoeff U = (if j₀ = 1728 then 1728 else -1728) ∧ ∀ n, ∃ z : ℤ, coeff n U = z := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  set t : LaurentSeries K := HahnSeries.single 1 1 with ht
  have hX : HahnSeries.ofPowerSeries ℤ K X = t := HahnSeries.ofPowerSeries_X
  have key : ∀ k : ℕ, 0 < k →
      HahnSeries.ofPowerSeries ℤ K (IsAbelianHeightsLtPred24 k) * (1 - t ^ k) = 1 := fun k hk => by
    rw [← hX, ← map_pow, ← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub, ← map_mul,
      abelian_heights_prop_lem_646 k hk, map_one]
  have hcoeff : ∀ (k : ℕ) (c : ℤ) (n : ℕ),
      ∃ z : ℤ, coeff n (PowerSeries.C (c : K) * IsAbelianHeightsLtPred24 (K := K) k) = (z : K) :=
    fun k c n => by
    refine ⟨c * (if k ∣ n then 1 else 0), ?_⟩
    rw [PowerSeries.coeff_C_mul, IsAbelianHeightsLtPred24, coeff_mk]
    split_ifs <;> push_cast <;> ring
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [h0, ↓reduceIte]
    refine ⟨PowerSeries.C ((-1728 : ℤ) : K) * IsAbelianHeightsLtPred24 3, ?_, by simp [IsAbelianHeightsLtPred24],
      hcoeff 3 (-1728)⟩
    have hA1 := key 3 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (IsAbelianHeightsLtPred24 3)
    have core_arithmetic_eq_lem_1284 : (1 - t ^ 3) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (abelianHeightsDef_358 (0 : ℤ) t).Δ = -1259712 * (1 - t ^ 3) := by
      simp only [abelianHeightsDef_358, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h_le_hyp_10234 : (abelianHeightsDef_358 (0 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) core_arithmetic_eq_lem_1284
    have h_eq_hyp_1426 : (abelianHeightsDef_358 (0 : ℤ) t).c₄ = 1296 * t := by
      simp only [abelianHeightsDef_358, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hC : HahnSeries.C (((-1728 : ℤ) : K)) = (-1728 : LaurentSeries K) := by
      push_cast; rw [map_neg, map_ofNat]
    rw [jInv, hC, sub_eq_iff_eq_add, div_eq_iff h_le_hyp_10234, hΔ, h_eq_hyp_1426]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 3) * hA1
  · simp only [↓reduceIte]
    refine ⟨PowerSeries.C ((1728 : ℤ) : K) * IsAbelianHeightsLtPred24 2, ?_, by simp [IsAbelianHeightsLtPred24], hcoeff 2 1728⟩
    have hA1 := key 2 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (IsAbelianHeightsLtPred24 2)
    have core_arithmetic_eq_lem_1284 : (1 - t ^ 2) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (abelianHeightsDef_358 (1728 : ℤ) t).Δ = 1259712 * (1 - t ^ 2) := by
      simp only [abelianHeightsDef_358, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h_le_hyp_10234 : (abelianHeightsDef_358 (1728 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) core_arithmetic_eq_lem_1284
    have h_eq_hyp_1426 : (abelianHeightsDef_358 (1728 : ℤ) t).c₄ = 1296 := by
      simp only [abelianHeightsDef_358, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hC : HahnSeries.C (((1728 : ℤ) : K)) = (1728 : LaurentSeries K) := by
      push_cast; rw [map_ofNat]
    rw [jInv, hC, sub_eq_iff_eq_add, div_eq_iff h_le_hyp_10234, hΔ, h_eq_hyp_1426]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 2) * hA1

open Classical in
theorem abelian_heights_eq_zero_lem_220 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    (P : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point) (hP : P ≠ 0) (hx : P.xRep 0 = 0) :
    (if j₀ = 1728 then 2 else 3) • P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  subst hx
  have heq := h.1
  rw [Affine.equation_iff] at heq
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [abelianHeightsDef_358, h0, ↓reduceIte] at heq
    have hy : y ≠ (abelianHeightsDef_358 (0 : ℤ)  (0 : K)).toAffine.negY 0 y := by
      simp only [Affine.negY, abelianHeightsDef_358, h0, ↓reduceIte]
      intro h'
      have hy0 : y = 0 := by linear_combination h' / 2
      subst hy0
      norm_num at heq
    have h2 : Affine.Point.some 0 y h + Affine.Point.some 0 y h = -Affine.Point.some 0 y h := by
      rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq]
      have hs : (abelianHeightsDef_358 (0 : ℤ) (0 : K)).toAffine.slope 0 0 y y = 0 := by
        rw [Affine.slope_of_Y_ne rfl hy]
        simp [abelianHeightsDef_358]
      constructor
      · rw [Affine.addX, hs]; simp [abelianHeightsDef_358]
      · rw [Affine.addY, Affine.negAddY, Affine.addX, hs]
        simp [Affine.negY, abelianHeightsDef_358]
    simp only [h0, ↓reduceIte]
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul, h2, neg_add_cancel]
  · simp only [abelianHeightsDef_358, ↓reduceIte] at heq
    have hy0 : y = 0 := by
      have hy2 : y ^ 2 = 0 := by linear_combination heq
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
    subst hy0
    simp only [↓reduceIte]
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, abelianHeightsDef_358])

end Corollaries
