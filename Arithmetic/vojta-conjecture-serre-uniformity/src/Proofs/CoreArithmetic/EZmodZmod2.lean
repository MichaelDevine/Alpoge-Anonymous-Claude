module

public import Proofs.MatrixLinear.EAbsLe2442

@[expose] public section

namespace AbelianHeightsNs304.E
open Corollaries hiding primeDef_196 CoreArithmeticNs3226 injDegDef prodZmodDef sumZmodDef_16 sumZmodDef_18 sumZmodDef combinatoricsGraphDef_172 combinatoricsGraphDef_58
  sumDef_356 discrDef_4 combinatoricsGraphDef_222 combinatoricsGraphDef_288 combinatoricsGraphDef_574 sumZmodDef_20 mvpolyPolyMvpolyDef_148 detSumZmodDef ComplexAnalyticNs148

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : CoreArithmeticNs30 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : CoreArithmeticNs30 p}

private noncomputable def zmodZmodDef_2 (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def zmodDef_318 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (injDegDef c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - zmodZmodDef_2 x z₁ z₂)

private noncomputable def zmodZmodDef_200 (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def zmodDef_284 (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (zmodZmodDef_224 (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - zmodZmodDef_200 x z)

private noncomputable def sumProdZmodDef (c : primeDef_196 p) (ψ : CoreArithmeticNs30 p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (injDegDef c ψ a b d).toNat

private theorem sum_eq_lem_176 (τ₁ τ₂ : ℍ) :
    sumZmodDef_16 c ψ τ₁ τ₂ = ∑' x, zmodDef_318 c ψ x τ₁ τ₂ := rfl

private theorem det_sum_zmod_le_lem (τ : ℍ) : sumZmodDef_18 0 c ψ τ = ∑' x, zmodDef_284 c ψ x τ := rfl

private theorem core_arithmetic_le_of_det_zmod_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ injDegDef c ψ a b d := by
  obtain ⟨-, -, -, polynomial_rings_le_of_mvpoly_poly_lem_152, hcong, -, mvpoly_poly_log_height_exists_lem_14, -⟩ := H.2.2 ψ hψ
  unfold injDegDef
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (zmodZmodDef_224 (p := p) a b d).det
    · have h := (mvpoly_poly_log_height_exists_lem_14 (a * d) (zmodZmodDef_224 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (zmodZmodDef_224 (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (zmodZmodDef_224 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem core_arithmetic_eq_of_det_lem_24 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) (τ₁ τ₂ : ℍ) :
    prodZmodDef c ψ m₀ τ₁ τ₂ = sumProdZmodDef c ψ m₀ τ₁ τ₂ := by
  unfold prodZmodDef sumProdZmodDef
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (core_arithmetic_le_of_det_zmod_lem H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem det_abs_le_lem_10 (H : CoreArithmeticNs3226 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : CoreArithmeticNs30 p, ψ.ArtinGaloisNs846 t → ∀ (m : ℤ) (X : matrixZmodDef_32 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.det_abs_le_lem_2
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem core_arithmetic_le_lem_2546 {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have matrix_det_le_of_cont_lem : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs matrix_det_le_of_cont_lem]

private theorem core_arithmetic_lt_lem_904 {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem norm_le_lem_788 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem norm_le_lem_878 {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have core_arithmetic_eq_lem_15176 : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have abs_sum_le_lem_246 : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) abs_sum_le_lem_246]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 hu0

private theorem zmod_eq_lem_624 {ρ₁ ρ₂ : ℝ} (h_le_hyp_8158 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (h_le_hyp_11122 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_le_hyp_8158 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_le_hyp_11122 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem zmod_eq_lem_594 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem norm_le_of_abs_lem_50 {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_32 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (h_le_hyp_12318 : ρ₁ ≤ 1) (h_le_hyp_13762 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖zmodZmodDef_2 x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖zmodDef_318 c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have h_lt_hyp_612 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have h_le_hyp_15446 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have h_step_hyp_24144 : ‖zmodZmodDef_2 (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [zmodZmodDef_2, ZMod.stdAddChar_apply]
  have h_step_hyp_47216 : ‖zmodZmodDef_2 (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [h_step_hyp_24144]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one h_lt_hyp_612 h_le_hyp_12318 (by omega))
          (pow_le_of_le_one h_le_hyp_15446 h_le_hyp_13762 (by omega)) (by positivity) h_lt_hyp_612
      _ ≤ 1 / 2 := hρ
  refine ⟨h_step_hyp_47216, ?_⟩
  have diff_on_diff_exists_lem_8 : ‖Complex.log (1 - zmodZmodDef_2 (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -zmodZmodDef_2 (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, h_step_hyp_24144] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := core_arithmetic_le_lem_2546 (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have h_step_hyp_40776 : ‖(injDegDef c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖zmodDef_318 c ψ (i, b, j) z₁ z₂‖ =
        ‖(injDegDef c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - zmodZmodDef_2 (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul h_step_hyp_40776 diff_on_diff_exists_lem_8 (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem norm_le_of_abs_zmod_lem {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_32 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (h_eq_hyp_166 : 0 < Y₁) (h_eq_hyp_428 : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖zmodZmodDef_2 x z₁ z₂‖ ≤ 1 / 2 ∧ ‖zmodDef_318 c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := h_eq_hyp_166.trans h₁
  have hy₂ : 0 < z₂.im := h_eq_hyp_428.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have h_le_hyp_832 : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have matrix_linear_eq_lem_5150 : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy h_eq_hyp_5614
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_832 hy.le, mul_lt_mul_of_pos_left h_eq_hyp_5614 ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have h_step_hyp_19990 : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ h_eq_hyp_166.le h_eq_hyp_428.le
    have e : 4 * (l * z₁.im) * (l * z₂.im) =
        z₁.im * z₂.im / ((p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2)) := by
      rw [hl]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hsum : p / π ≤ Y₁ + Y₂ := by
    have h1 : (p / π) ^ 2 / 4 ≤ Y₁ * Y₂ := by
      refine le_trans ?_ hY
      rw [show ((p : ℝ) / π) ^ 2 / 4 = p ^ 2 * 1 / (4 * π ^ 2) by ring]
      gcongr
      exact one_le_pow₀ (by linarith)
    have h2 : (p / π) ^ 2 ≤ (Y₁ + Y₂) ^ 2 := by nlinarith [sq_nonneg (Y₁ - Y₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hρ : exp (-π * Y₁ / p) * exp (-π * Y₂ / p) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    have h3 : 1 ≤ π / p * (Y₁ + Y₂) := by
      calc (1 : ℝ) = π / p * (p / π) := by field_simp
        _ ≤ π / p * (Y₁ + Y₂) := by gcongr
    linarith [show -π * Y₁ / p + -π * Y₂ / p = -(π / p * (Y₁ + Y₂)) by ring]
  exact norm_le_of_abs_lem_50 hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact matrix_linear_eq_lem_5150 hy₁ h₁) (by rw [norm_qParam]; exact matrix_linear_eq_lem_5150 hy₂ h₂)
    (core_arithmetic_lt_lem_904 h_eq_hyp_166).le (core_arithmetic_lt_lem_904 h_eq_hyp_428).le hρ x

private theorem norm_le_of_abs_lem_26 {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_32 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖zmodZmodDef_200 x z‖ ≤ ρ ∧ ‖zmodDef_284 c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have h_lt_hyp_894 : 0 ≤ ρ := (norm_nonneg _).trans hq
  have h_step_hyp_24144 : ‖zmodZmodDef_200 (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [zmodZmodDef_200, ZMod.stdAddChar_apply]
  have deriv_coeff_nat_deg_le_lem_6 : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have h_step_hyp_47216 : ‖zmodZmodDef_200 (i, b) z‖ ≤ ρ := by
    rw [h_step_hyp_24144]
    exact deriv_coeff_nat_deg_le_lem_6.trans (pow_le_of_le_one h_lt_hyp_894 hρ.le (by omega))
  refine ⟨h_step_hyp_47216, ?_⟩
  have diff_on_diff_exists_lem_8 := norm_le_lem_878 h_step_hyp_47216 hρ
  rw [h_step_hyp_24144] at diff_on_diff_exists_lem_8
  have h_step_hyp_40776 : ‖(c ψ 0 (zmodZmodDef_224 (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (zmodZmodDef_224 (i + 1 : ℕ) b 0)
  have val_fld_5594 : 0 ≤ C := (norm_nonneg _).trans h_step_hyp_40776
  have core_arithmetic_eq_lem_15176 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖zmodDef_284 c ψ (i, b) z‖ = ‖(c ψ 0 (zmodZmodDef_224 (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - zmodZmodDef_200 (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul h_step_hyp_40776 diff_on_diff_exists_lem_8 (norm_nonneg _) val_fld_5594
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem core_arithmetic_mem_of_norm_lem_10 {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem diff_eq_of_norm_zmod_lem (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zmodZmodDef_2 x z w‖ < 1) : DifferentiableAt ℂ (fun z => zmodDef_318 c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodZmodDef_2 x z w) z := by
    unfold zmodZmodDef_2; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (core_arithmetic_mem_of_norm_lem_10 h))

private theorem diff_eq_of_norm_zmod_lem_2 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zmodZmodDef_2 x w z‖ < 1) : DifferentiableAt ℂ (fun z => zmodDef_318 c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodZmodDef_2 x w z) z := by
    unfold zmodZmodDef_2; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (core_arithmetic_mem_of_norm_lem_10 h))

private theorem diff_eq_of_norm_zmod_lem_4 (x : ℕ × ZMod p) {z : ℂ} (h : ‖zmodZmodDef_200 x z‖ < 1) :
    DifferentiableAt ℂ (fun z => zmodDef_284 c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodZmodDef_200 x z) z := by
    unfold zmodZmodDef_200; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (core_arithmetic_mem_of_norm_lem_10 h))

private theorem cont_eq_of_norm_zmod_lem (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖zmodZmodDef_2 x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => zmodDef_318 c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => zmodZmodDef_2 x w.1 w.2) w := by
    unfold zmodZmodDef_2; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (core_arithmetic_mem_of_norm_lem_10 h))

private theorem diff_eq_lem_32 (w : ℂ) :
    Differentiable ℂ fun z => sumProdZmodDef c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold sumProdZmodDef; fun_prop

private theorem diff_eq_lem_74 (w : ℂ) :
    Differentiable ℂ fun z => sumProdZmodDef c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold sumProdZmodDef; fun_prop

private theorem cont_eq_lem_352 : Continuous fun w : ℂ × ℂ => sumProdZmodDef c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold sumProdZmodDef; fun_prop

private theorem core_arithmetic_eq_lem_17452 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem CoreArithmeticNs3226.diff_on_diff_lt_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => combinatoricsGraphDef_58 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := det_abs_le_lem_10 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_step_hyp_7584
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have core_arithmetic_prop_lem_2620 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_eq_hyp_166 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_zmod_mem_hyp_2 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_le_of_abs_zmod_lem (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_eq_hyp_166 (half_pos hy) hY (core_arithmetic_prop_lem_2620 z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    norm_le_lem_788 h_eq_hyp_166.le (core_arithmetic_prop_lem_2620 z hz)
  have hρ := core_arithmetic_lt_lem_904 (p := p) h_eq_hyp_166
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : DifferentiableOn ℂ (fun z => ∑' x, zmodDef_318 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_eq_lem_624 (by positivity) hρ (by positivity) (core_arithmetic_lt_lem_904 (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (diff_eq_of_norm_zmod_lem x
        (((h_zmod_mem_hyp_2 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_zmod_mem_hyp_2 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, zmodDef_284 c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_eq_lem_594 (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (diff_eq_of_norm_zmod_lem_4 x
        (((norm_le_of_abs_lem_26 (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (norm_le_of_abs_lem_26 (hc ψ hψ) (hq z hz) hρ x).2)
  have h_eq_hyp_1326 : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) *
      sumProdZmodDef c ψ m₀ z τ₂ * Complex.exp ((∑' x, zmodDef_318 c ψ x z τ₂) + ∑' x, zmodDef_284 c ψ x z))
      U :=
    ((differentiableOn_const _).mul (diff_eq_lem_32 _).differentiableOn).mul
      (polynomial_rings_le_of_mvpoly_poly_lem_152.add hunit).cexp
  refine h_eq_hyp_1326.congr fun z hz => ?_
  simp only [combinatoricsGraphDef_58, core_arithmetic_eq_of_det_lem_24 H hψ, sum_eq_lem_176, det_sum_zmod_le_lem,
    core_arithmetic_eq_lem_17452 h_eq_hyp_166.le (core_arithmetic_prop_lem_2620 z hz)]

theorem CoreArithmeticNs3226.diff_on_diff_lt_of_det_lem_2 (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => combinatoricsGraphDef_172 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := det_abs_le_lem_10 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_step_hyp_7584
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have core_arithmetic_prop_lem_2620 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_eq_hyp_166 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_zmod_mem_hyp_2 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_le_of_abs_zmod_lem (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_eq_hyp_166 (half_pos hy) hY (core_arithmetic_prop_lem_2620 z hz)
      (half_lt_self hy) x
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : DifferentiableOn ℂ (fun z => ∑' x, zmodDef_318 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_eq_lem_624 (by positivity) (core_arithmetic_lt_lem_904 h_eq_hyp_166) (by positivity)
        (core_arithmetic_lt_lem_904 (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (diff_eq_of_norm_zmod_lem x
        (((h_zmod_mem_hyp_2 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_zmod_mem_hyp_2 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_eq_hyp_1326 : DifferentiableOn ℂ (fun z => qParam p z ^ (-sumZmodDef 0 c ψ m₀) *
      qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) * sumProdZmodDef c ψ m₀ z τ₂ *
        Complex.exp (∑' x, zmodDef_318 c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (diff_eq_lem_32 _).differentiableOn).mul
      polynomial_rings_le_of_mvpoly_poly_lem_152.cexp
  refine h_eq_hyp_1326.congr fun z hz => ?_
  simp only [combinatoricsGraphDef_172, core_arithmetic_eq_of_det_lem_24 H hψ, sum_eq_lem_176, core_arithmetic_eq_lem_17452 h_eq_hyp_166.le (core_arithmetic_prop_lem_2620 z hz)]

theorem CoreArithmeticNs3226.diff_on_diff_lt_of_det_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F)
    (hψ : ψ.ArtinGaloisNs846 t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => combinatoricsGraphDef_172 c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := det_abs_le_lem_10 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with h_step_hyp_7584
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have core_arithmetic_prop_lem_2620 : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have h_eq_hyp_428 : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have h_zmod_mem_hyp_2 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_le_of_abs_zmod_lem (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) h_eq_hyp_428 hY
      (half_lt_self hy) (core_arithmetic_prop_lem_2620 z hz) x
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : DifferentiableOn ℂ (fun z => ∑' x, zmodDef_318 c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_eq_lem_624 (by positivity) (core_arithmetic_lt_lem_904 (half_pos hy)) (by positivity)
        (core_arithmetic_lt_lem_904 h_eq_hyp_428) (3 / 2 * C))
      (fun x z hz => (diff_eq_of_norm_zmod_lem_2 x
        (((h_zmod_mem_hyp_2 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_zmod_mem_hyp_2 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_eq_hyp_1326 : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) *
      qParam p z ^ (-sumZmodDef 1 c ψ m₀) * sumProdZmodDef c ψ m₀ τ₁ z *
        Complex.exp (∑' x, zmodDef_318 c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (diff_eq_lem_74 _).differentiableOn).mul polynomial_rings_le_of_mvpoly_poly_lem_152.cexp
  refine h_eq_hyp_1326.congr fun z hz => ?_
  simp only [combinatoricsGraphDef_172, core_arithmetic_eq_of_det_lem_24 H hψ, sum_eq_lem_176, core_arithmetic_eq_lem_17452 h_eq_hyp_428.le (core_arithmetic_prop_lem_2620 z hz)]

theorem CoreArithmeticNs3226.cont_abs_lt_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.ArtinGaloisNs846 t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => combinatoricsGraphDef_172 c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := det_abs_le_lem_10 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have h_eq_hyp_8942 : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have h_zmod_mem_hyp_2 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    norm_le_of_abs_zmod_lem hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ContinuousOn (fun w : ℂ × ℂ => ∑' x, zmodDef_318 c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (cont_eq_of_norm_zmod_lem x
        (((h_zmod_mem_hyp_2 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (zmod_eq_lem_624 (by positivity) (core_arithmetic_lt_lem_904 (half_pos h1)) (by positivity)
        (core_arithmetic_lt_lem_904 (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (h_zmod_mem_hyp_2 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have h_eq_hyp_1326 : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-sumZmodDef 0 c ψ m₀) *
      qParam p w.2 ^ (-sumZmodDef 1 c ψ m₀) * sumProdZmodDef c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, zmodDef_318 c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      cont_eq_lem_352.continuousOn).mul (Complex.continuous_exp.comp_continuousOn polynomial_rings_le_of_mvpoly_poly_lem_152)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (h_eq_hyp_1326.continuousAt (h_eq_hyp_8942.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, combinatoricsGraphDef_172, core_arithmetic_eq_of_det_lem_24 H hψ, sum_eq_lem_176]

end AbelianHeightsNs304.E
