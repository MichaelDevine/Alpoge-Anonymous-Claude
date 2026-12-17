module

public import Proofs.Integration.IntegralMatrixDetLe3

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

private noncomputable def zmodComplexDef_2 (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def zmodComplexLogDef_4 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (auxDef_3239 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - zmodComplexDef_2 x z₁ z₂)

private noncomputable def zmodComplexDef_16 (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def zmodComplexLogDef_3 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (zmodDef_243 (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - zmodComplexDef_16 x z)

private noncomputable def zmodComplexFinsetDef_4 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (auxDef_3239 c ψ a b d).toNat

private theorem sum_eq_lem_49 (τ₁ τ₂ : ℍ) :
    zmodComplexLogDef c ψ τ₁ τ₂ = ∑' x, zmodComplexLogDef_4 c ψ x τ₁ τ₂ := rfl

private theorem sum_eq_lem_793 (τ : ℍ) : zmodComplexLogDef_2 0 c ψ τ = ∑' x, zmodComplexLogDef_3 c ψ x τ := rfl

private theorem le_of_zmod_lem_49 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ auxDef_3239 c ψ a b d := by
  obtain ⟨-, -, -, aux_sym_8976, hcong, -, aux_sym_10215, -⟩ := H.2.2 ψ hψ
  unfold auxDef_3239
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (zmodDef_243 (p := p) a b d).det
    · have h := (aux_sym_10215 (a * d) (zmodDef_243 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (zmodDef_243 (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (zmodDef_243 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [aux_sym_8976 _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem aux_eq_lem_9941 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (τ₁ τ₂ : ℍ) :
    zmodComplexFinsetDef_3 c ψ m₀ τ₁ τ₂ = zmodComplexFinsetDef_4 c ψ m₀ τ₁ τ₂ := by
  unfold zmodComplexFinsetDef_3 zmodComplexFinsetDef_4
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_zmod_lem_49 H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem aux_le_lem_5940 (H : AuxNs5506 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : AuxStruct7 p, ψ.AuxStruct101 t → ∀ (m : ℤ) (X : matrixZmodDef_42 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.exp_le_lem_49
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem aux_le_lem_3829 {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have aux_sym_5150 : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs aux_sym_5150]

private theorem exp_lt_lem_26 {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem norm_exp_le_lem_27 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem complex_norm_le_lem_113 {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have aux_sym_6589 : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have aux_sym_10642 : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) aux_sym_10642]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right aux_sym_6589 hu0

private theorem zmod_lem_92 {ρ₁ ρ₂ : ℝ} (h_step_29281 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (h_step_39801 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_step_29281 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_step_39801 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem zmod_lem_89 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem norm_le_of_zmod_complex_lem_4 {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_42 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (h_step_44265 : ρ₁ ≤ 1) (h_step_49900 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖zmodComplexDef_2 x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖zmodComplexLogDef_4 c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have h_step_15905 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have h_step_56144 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have h_step_21392 : ‖zmodComplexDef_2 (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [zmodComplexDef_2, ZMod.stdAddChar_apply]
  have h_step_41736 : ‖zmodComplexDef_2 (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [h_step_21392]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one h_step_15905 h_step_44265 (by omega))
          (pow_le_of_le_one h_step_56144 h_step_49900 (by omega)) (by positivity) h_step_15905
      _ ≤ 1 / 2 := hρ
  refine ⟨h_step_41736, ?_⟩
  have aux_sym_5417 : ‖Complex.log (1 - zmodComplexDef_2 (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -zmodComplexDef_2 (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, h_step_21392] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := aux_le_lem_3829 (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have h_step_36023 : ‖(auxDef_3239 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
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
  calc ‖zmodComplexLogDef_4 c ψ (i, b, j) z₁ z₂‖ =
        ‖(auxDef_3239 c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - zmodComplexDef_2 (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul h_step_36023 aux_sym_5417 (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem norm_exp_le_of_zmod_lem {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_42 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (h_step_1081 : 0 < Y₁) (h_step_2773 : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖zmodComplexDef_2 x z₁ z₂‖ ≤ 1 / 2 ∧ ‖zmodComplexLogDef_4 c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := h_step_1081.trans h₁
  have hy₂ : 0 < z₂.im := h_step_2773.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have h_step_2991 : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have aux_sym_4200 : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy h_step_32276
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right h_step_2991 hy.le, mul_lt_mul_of_pos_left h_step_32276 ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have h_step_17688 : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ h_step_1081.le h_step_2773.le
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
  exact norm_le_of_zmod_complex_lem_4 hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact aux_sym_4200 hy₁ h₁) (by rw [norm_qParam]; exact aux_sym_4200 hy₂ h₂)
    (exp_lt_lem_26 h_step_1081).le (exp_lt_lem_26 h_step_2773).le hρ x

private theorem norm_le_of_zmod_complex_lem_2 {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : matrixZmodDef_42 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖zmodComplexDef_16 x z‖ ≤ ρ ∧ ‖zmodComplexLogDef_3 c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have h_step_22640 : 0 ≤ ρ := (norm_nonneg _).trans hq
  have h_step_21392 : ‖zmodComplexDef_16 (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [zmodComplexDef_16, ZMod.stdAddChar_apply]
  have aux_sym_5406 : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have h_step_41736 : ‖zmodComplexDef_16 (i, b) z‖ ≤ ρ := by
    rw [h_step_21392]
    exact aux_sym_5406.trans (pow_le_of_le_one h_step_22640 hρ.le (by omega))
  refine ⟨h_step_41736, ?_⟩
  have aux_sym_5417 := complex_norm_le_lem_113 h_step_41736 hρ
  rw [h_step_21392] at aux_sym_5417
  have h_step_36023 : ‖(c ψ 0 (zmodDef_243 (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (zmodDef_243 (i + 1 : ℕ) b 0)
  have aux_sym_9176 : 0 ≤ C := (norm_nonneg _).trans h_step_36023
  have aux_sym_6589 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖zmodComplexLogDef_3 c ψ (i, b) z‖ = ‖(c ψ 0 (zmodDef_243 (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - zmodComplexDef_16 (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul h_step_36023 aux_sym_5417 (norm_nonneg _) aux_sym_9176
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem complex_mem_of_norm_lem {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem complex_deriv_of_zmod_lem (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zmodComplexDef_2 x z w‖ < 1) : DifferentiableAt ℂ (fun z => zmodComplexLogDef_4 c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodComplexDef_2 x z w) z := by
    unfold zmodComplexDef_2; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (complex_mem_of_norm_lem h))

private theorem complex_deriv_of_zmod_lem_2 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zmodComplexDef_2 x w z‖ < 1) : DifferentiableAt ℂ (fun z => zmodComplexLogDef_4 c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodComplexDef_2 x w z) z := by
    unfold zmodComplexDef_2; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (complex_mem_of_norm_lem h))

private theorem complex_deriv_of_zmod_lem_3 (x : ℕ × ZMod p) {z : ℂ} (h : ‖zmodComplexDef_16 x z‖ < 1) :
    DifferentiableAt ℂ (fun z => zmodComplexLogDef_3 c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zmodComplexDef_16 x z) z := by
    unfold zmodComplexDef_16; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (complex_mem_of_norm_lem h))

private theorem complex_continuous_of_zmod_lem (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖zmodComplexDef_2 x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => zmodComplexLogDef_4 c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => zmodComplexDef_2 x w.1 w.2) w := by
    unfold zmodComplexDef_2; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (complex_mem_of_norm_lem h))

private theorem complex_deriv_lem_67 (w : ℂ) :
    Differentiable ℂ fun z => zmodComplexFinsetDef_4 c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold zmodComplexFinsetDef_4; fun_prop

private theorem complex_deriv_lem_140 (w : ℂ) :
    Differentiable ℂ fun z => zmodComplexFinsetDef_4 c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold zmodComplexFinsetDef_4; fun_prop

private theorem complex_continuous_lem_23 : Continuous fun w : ℂ × ℂ => zmodComplexFinsetDef_4 c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold zmodComplexFinsetDef_4; fun_prop

private theorem complex_eq_lem_509 {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem AuxNs5506.complex_deriv_lt_lem_6 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => complexExpDef_4 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := aux_le_lem_5940 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_step_6651
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have aux_sym_7472 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_step_1081 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_step_50715 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_exp_le_of_zmod_lem (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_step_1081 (half_pos hy) hY (aux_sym_7472 z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    norm_exp_le_lem_27 h_step_1081.le (aux_sym_7472 z hz)
  have hρ := exp_lt_lem_26 (p := p) h_step_1081
  have aux_sym_8976 : DifferentiableOn ℂ (fun z => ∑' x, zmodComplexLogDef_4 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_lem_92 (by positivity) hρ (by positivity) (exp_lt_lem_26 (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (complex_deriv_of_zmod_lem x
        (((h_step_50715 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_step_50715 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, zmodComplexLogDef_3 c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_lem_89 (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (complex_deriv_of_zmod_lem_3 x
        (((norm_le_of_zmod_complex_lem_2 (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (norm_le_of_zmod_complex_lem_2 (hc ψ hψ) (hq z hz) hρ x).2)
  have h_step_7688 : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) *
      zmodComplexFinsetDef_4 c ψ m₀ z τ₂ * Complex.exp ((∑' x, zmodComplexLogDef_4 c ψ x z τ₂) + ∑' x, zmodComplexLogDef_3 c ψ x z))
      U :=
    ((differentiableOn_const _).mul (complex_deriv_lem_67 _).differentiableOn).mul
      (aux_sym_8976.add hunit).cexp
  refine h_step_7688.congr fun z hz => ?_
  simp only [complexExpDef_4, aux_eq_lem_9941 H hψ, sum_eq_lem_49, sum_eq_lem_793,
    complex_eq_lem_509 h_step_1081.le (aux_sym_7472 z hz)]

theorem AuxNs5506.complex_deriv_lt_lem_12 (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.AuxStruct101 t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := aux_le_lem_5940 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_step_6651
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have aux_sym_7472 : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_step_1081 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_step_50715 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_exp_le_of_zmod_lem (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_step_1081 (half_pos hy) hY (aux_sym_7472 z hz)
      (half_lt_self hy) x
  have aux_sym_8976 : DifferentiableOn ℂ (fun z => ∑' x, zmodComplexLogDef_4 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_lem_92 (by positivity) (exp_lt_lem_26 h_step_1081) (by positivity)
        (exp_lt_lem_26 (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (complex_deriv_of_zmod_lem x
        (((h_step_50715 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_step_50715 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_step_7688 : DifferentiableOn ℂ (fun z => qParam p z ^ (-zmodFinsetSumDef 0 c ψ m₀) *
      qParam p τ₂ ^ (-zmodFinsetSumDef 1 c ψ m₀) * zmodComplexFinsetDef_4 c ψ m₀ z τ₂ *
        Complex.exp (∑' x, zmodComplexLogDef_4 c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (complex_deriv_lem_67 _).differentiableOn).mul
      aux_sym_8976.cexp
  refine h_step_7688.congr fun z hz => ?_
  simp only [complexExpDef_6, aux_eq_lem_9941 H hψ, sum_eq_lem_49, complex_eq_lem_509 h_step_1081.le (aux_sym_7472 z hz)]

theorem AuxNs5506.complex_deriv_lt_lem_15 (H : AuxNs5506 t N₀ m₀ c F)
    (hψ : ψ.AuxStruct101 t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => complexExpDef_6 c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := aux_le_lem_5940 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with h_step_6651
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have aux_sym_7472 : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have h_step_2773 : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have h_step_50715 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    norm_exp_le_of_zmod_lem (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) h_step_2773 hY
      (half_lt_self hy) (aux_sym_7472 z hz) x
  have aux_sym_8976 : DifferentiableOn ℂ (fun z => ∑' x, zmodComplexLogDef_4 c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (zmod_lem_92 (by positivity) (exp_lt_lem_26 (half_pos hy)) (by positivity)
        (exp_lt_lem_26 h_step_2773) (3 / 2 * C))
      (fun x z hz => (complex_deriv_of_zmod_lem_2 x
        (((h_step_50715 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_step_50715 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_step_7688 : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) *
      qParam p z ^ (-zmodFinsetSumDef 1 c ψ m₀) * zmodComplexFinsetDef_4 c ψ m₀ τ₁ z *
        Complex.exp (∑' x, zmodComplexLogDef_4 c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (complex_deriv_lem_140 _).differentiableOn).mul aux_sym_8976.cexp
  refine h_step_7688.congr fun z hz => ?_
  simp only [complexExpDef_6, aux_eq_lem_9941 H hψ, sum_eq_lem_49, complex_eq_lem_509 h_step_2773.le (aux_sym_7472 z hz)]

theorem AuxNs5506.continuous_lt_lem (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => complexExpDef_6 c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := aux_le_lem_5940 H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have h_step_51250 : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have h_step_50715 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    norm_exp_le_of_zmod_lem hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have aux_sym_8976 : ContinuousOn (fun w : ℂ × ℂ => ∑' x, zmodComplexLogDef_4 c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (complex_continuous_of_zmod_lem x
        (((h_step_50715 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (zmod_lem_92 (by positivity) (exp_lt_lem_26 (half_pos h1)) (by positivity)
        (exp_lt_lem_26 (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (h_step_50715 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have h_step_7688 : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-zmodFinsetSumDef 0 c ψ m₀) *
      qParam p w.2 ^ (-zmodFinsetSumDef 1 c ψ m₀) * zmodComplexFinsetDef_4 c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, zmodComplexLogDef_4 c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      complex_continuous_lem_23.continuousOn).mul (Complex.continuous_exp.comp_continuousOn aux_sym_8976)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (h_step_7688.continuousAt (h_step_51250.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, complexExpDef_6, aux_eq_lem_9941 H hψ, sum_eq_lem_49]

end AuxNs3512.E
