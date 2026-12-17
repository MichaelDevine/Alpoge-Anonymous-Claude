module
public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldLe219
public import Proofs.Measure.MeasureGaloisNumberFieldLe266
public import Proofs.Finset.LogNnrealFinsetEq2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

namespace AuxNs4082

theorem exp_log_le_lem_45 {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + Real.exp t) ≤ t + 1 := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  nlinarith

theorem log_le_lem_708 {y Z : ℝ} {k : ℕ} (hy : 0 < y) (aux_sym_5944 : 1 ≤ Z) (h : y ≤ Z ^ k) :
    Real.log y ≤ k * Z := by
  calc Real.log y ≤ Real.log (Z ^ k) := Real.log_le_log hy h
    _ = k * Real.log Z := Real.log_pow Z k
    _ ≤ k * Z := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Z)
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith

theorem aux_le_lem_6667 {Z ρ aux_sym_9065 : ℝ} {k : ℕ} (aux_sym_5944 : 100 ≤ Z) (h_step_3592 : ρ ≤ Z) (h_step_35407 : 0 ≤ aux_sym_9065) (h_step_11638 : aux_sym_9065 ≤ Z) :
    Z / ((24 * (aux_sym_9065 + 1) * Z ^ k)⁻¹ / ρ) ≤ Z ^ (k + 4) := by
  rw [div_div_eq_mul_div, div_inv_eq_mul]
  have h_step_1054 : 0 ≤ Z := by linarith
  have a1 : Z * ρ ≤ Z * Z := mul_le_mul_of_nonneg_left h_step_3592 h_step_1054
  have a2 : Z * ρ * (24 * (aux_sym_9065 + 1)) ≤ Z * Z * (24 * (Z + 1)) :=
    mul_le_mul a1 (by linarith) (by linarith) (by positivity)
  have a3 : Z * Z * (24 * (Z + 1)) ≤ Z ^ 4 := by
    have : (0 : ℝ) ≤ Z * Z - 24 * Z - 24 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg h_step_1054 h_step_1054) this]
  have hZc : 0 ≤ Z ^ k := by positivity
  calc Z * ρ * (24 * (aux_sym_9065 + 1) * Z ^ k) = Z * ρ * (24 * (aux_sym_9065 + 1)) * Z ^ k := by ring
    _ ≤ Z ^ 4 * Z ^ k := mul_le_mul_of_nonneg_right (a2.trans a3) hZc
    _ = Z ^ (k + 4) := by ring

theorem aux_sym_9024 {Z ρ L₁ : ℝ} {k : ℕ} (aux_sym_5944 : 100 ≤ Z) (hk : 21 * ((k : ℝ) + 9) ≤ Z) (h_step_22640 : 0 ≤ ρ)
    (h_step_3592 : ρ ≤ Z) (hL₁ : L₁ ≤ ((k : ℝ) + 4) * Z) (h_step_34365 : 0 ≤ L₁) :
    ρ * (20 * Z * (1 + L₁)) + 1 + 1 ≤ Z ^ 4 := by
  have h_step_1054 : 0 ≤ Z := by linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a1 : 1 + L₁ ≤ ((k : ℝ) + 5) * Z := by nlinarith
  have a2 : 20 * Z * (1 + L₁) ≤ 20 * Z * (((k : ℝ) + 5) * Z) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : ρ * (20 * Z * (1 + L₁)) ≤ Z * (20 * Z * (((k : ℝ) + 5) * Z)) :=
    mul_le_mul h_step_3592 a2 (by positivity) h_step_1054
  have h_step_52626 : 1 ≤ Z ^ 3 := one_le_pow₀ (by linarith)
  have aux_sym_8407 : Z * (20 * Z * (((k : ℝ) + 5) * Z)) = 20 * ((k : ℝ) + 5) * Z ^ 3 := by ring
  have aux_sym_6691 : 21 * ((k : ℝ) + 5) * Z ^ 3 ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_5404 : (2 : ℝ) ≤ ((k : ℝ) + 5) * Z ^ 3 := by nlinarith
  have aux_sym_9087 : Z ^ 4 = Z * Z ^ 3 := by ring
  linarith

theorem log_le_of_exp_lem_4 {N Z x aux_sym_9065 δ e : ℝ} {k j : ℕ} (aux_sym_6804 : 0 < N) (hN : N ≤ Z ^ 4) (aux_sym_5944 : 100 ≤ Z)
    (hx1 : 1 ≤ x) (h_step_48475 : x ≤ Z) (h_step_35407 : 0 ≤ aux_sym_9065) (h_step_11638 : aux_sym_9065 ≤ Z) (he : e = (24 * (aux_sym_9065 + 1) * Z ^ k)⁻¹)
    (h_step_19475 : (x * (1 + Real.exp (Z ^ j)))⁻¹ ≤ δ) (hδ1 : δ ≤ 1) :
    Real.log (2 * N / min δ e) ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by
  have h_step_1054 : 0 ≤ Z := by linarith
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have hE : 0 ≤ Z ^ j := by positivity
  have hW : 0 < 24 * (aux_sym_9065 + 1) * Z ^ k := by positivity
  have h_step_1284 : 0 < e := by rw [he]; positivity
  have h_step_38746 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have : 1 ≤ Z ^ k := one_le_pow₀ aux_sym_1266
    nlinarith
  have h_step_4630 : 0 < δ := lt_of_lt_of_le (by positivity) h_step_19475
  have h_step_47924 : δ * e ≤ min δ e :=
    le_min (mul_le_of_le_one_right h_step_4630.le h_step_38746) (mul_le_of_le_one_left h_step_1284.le hδ1)
  have h_step_5999 : δ⁻¹ ≤ x * (1 + Real.exp (Z ^ j)) := inv_le_of_inv_le₀ (by positivity) h_step_19475
  have c1 : 2 * N / min δ e ≤ 2 * N / (δ * e) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos h_step_4630 h_step_1284) h_step_47924
  have c2 : 2 * N / (δ * e) = 2 * N * (24 * (aux_sym_9065 + 1) * Z ^ k) * δ⁻¹ := by
    rw [he]
    field_simp
  have aux_sym_10146 : 2 * N * (24 * (aux_sym_9065 + 1) * Z ^ k) ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) := by
    have : 0 ≤ Z ^ k := by positivity
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have aux_sym_10046 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ Z ^ (k + 7) := by
    have d1 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z :=
      mul_le_mul_of_nonneg_left h_step_48475 (by positivity)
    have d2 : 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * Z = 48 * (Z + 1) * (Z ^ 5 * Z ^ k) := by ring
    have d3 : Z ^ (k + 7) = Z ^ 2 * (Z ^ 5 * Z ^ k) := by ring
    have aux_sym_5663 : 48 * (Z + 1) ≤ Z ^ 2 := by nlinarith
    have aux_sym_6133 : 0 ≤ Z ^ 5 * Z ^ k := by positivity
    have aux_sym_7310 := mul_le_mul_of_nonneg_right aux_sym_5663 aux_sym_6133
    rw [d2] at d1
    rw [d3]
    linarith
  have aux_sym_4544 : 2 * N / min δ e ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := by
    refine c1.trans (c2.le.trans ?_)
    have p1 : 0 ≤ 2 * N * (24 * (aux_sym_9065 + 1) * Z ^ k) := by positivity
    calc 2 * N * (24 * (aux_sym_9065 + 1) * Z ^ k) * δ⁻¹
        ≤ 2 * N * (24 * (aux_sym_9065 + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) := mul_le_mul_of_nonneg_left h_step_5999 p1
      _ ≤ 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * (x * (1 + Real.exp (Z ^ j))) :=
          mul_le_mul_of_nonneg_right aux_sym_10146 (by positivity)
      _ = 2 * Z ^ 4 * (24 * (Z + 1) * Z ^ k) * x * (1 + Real.exp (Z ^ j)) := by ring
      _ ≤ Z ^ (k + 7) * (1 + Real.exp (Z ^ j)) := mul_le_mul_of_nonneg_right aux_sym_10046 (by positivity)
  have hpos : 0 < 2 * N / min δ e := div_pos (by linarith) (lt_min h_step_4630 h_step_1284)
  calc Real.log (2 * N / min δ e) ≤ Real.log (Z ^ (k + 7) * (1 + Real.exp (Z ^ j))) := Real.log_le_log hpos aux_sym_4544
    _ = Real.log (Z ^ (k + 7)) + Real.log (1 + Real.exp (Z ^ j)) := Real.log_mul (by positivity) (by positivity)
    _ ≤ ((k + 7 : ℕ) : ℝ) * Z + (Z ^ j + 1) := by
        have f1 := log_le_lem_708 (k := k + 7) (by positivity) aux_sym_1266 le_rfl
        have f2 := exp_log_le_lem_45 hE
        linarith
    _ = ((k : ℝ) + 7) * Z + Z ^ j + 1 := by push_cast; ring

theorem aux_sym_33 {Z x aux_sym_9065 ρ N ℓ h : ℝ} {k j : ℕ} (aux_sym_5944 : 100 ≤ Z) (hx1 : 1 ≤ x) (h_step_48475 : x ≤ Z) (h_step_35407 : 0 ≤ aux_sym_9065)
    (h_step_11638 : aux_sym_9065 ≤ Z) (h_step_22640 : 0 ≤ ρ) (h_step_3592 : ρ ≤ Z) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ Z ^ 4)
    (hℓ : ℓ ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1) (hk : 21 * ((k : ℝ) + 9) ≤ Z)
    (hh : Z ^ (10 * (k + j) + 100) ≤ h) :
    ρ * (aux_sym_9065 * (Z + 1)) + 0 + 2 * aux_sym_9065 * N * ℓ ≤ h / x := by
  have h_step_1054 : 0 ≤ Z := by linarith
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have hxpos : 0 < x := by linarith
  rw [le_div_iff₀ hxpos]
  have hP1 : 1 ≤ Z ^ j := one_le_pow₀ aux_sym_1266
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have g1 : ρ * (aux_sym_9065 * (Z + 1)) ≤ Z * (Z * (2 * Z)) :=
    mul_le_mul h_step_3592 (mul_le_mul h_step_11638 (by linarith) (by linarith) h_step_1054) (by positivity) h_step_1054
  have g2 : 2 * aux_sym_9065 * N ≤ 2 * Z * Z ^ 4 := by
    have := mul_le_mul h_step_11638 hN aux_sym_6804 h_step_1054
    linarith
  have hU : 0 ≤ ((k : ℝ) + 7) * Z + Z ^ j + 1 := by positivity
  have aux_sym_8244 : 2 * aux_sym_9065 * N * ℓ ≤ 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) :=
    (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans (mul_le_mul_of_nonneg_right g2 hU)
  have hW : 1 ≤ Z * Z ^ j := one_le_mul_of_one_le_of_one_le aux_sym_1266 hP1
  have aux_sym_10718 : ((k : ℝ) + 7) * Z + Z ^ j + 1 ≤ ((k : ℝ) + 9) * (Z * Z ^ j) := by
    have u1 : Z ≤ Z * Z ^ j := le_mul_of_one_le_right h_step_1054 hP1
    have aux_sym_8753 : Z ^ j ≤ Z * Z ^ j := le_mul_of_one_le_left (by positivity) aux_sym_1266
    have aux_sym_10939 : ((k : ℝ) + 7) * Z ≤ ((k : ℝ) + 7) * (Z * Z ^ j) := mul_le_mul_of_nonneg_left u1 (by positivity)
    nlinarith
  have aux_sym_1654 : Z * (Z * (2 * Z)) ≤ 2 * Z ^ 5 * (Z * Z ^ j) := by
    have v1 : Z * (Z * (2 * Z)) = 2 * Z ^ 3 := by ring
    have v2 : Z ^ 3 ≤ Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    have v3 : Z ^ 5 ≤ Z ^ 5 * (Z * Z ^ j) := le_mul_of_one_le_right (by positivity) hW
    rw [v1]
    linarith
  have aux_sym_4651 : 2 * Z * Z ^ 4 * (((k : ℝ) + 7) * Z + Z ^ j + 1) ≤ 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) := by
    have aux_sym_3055 : 2 * Z * Z ^ 4 = 2 * Z ^ 5 := by ring
    rw [aux_sym_3055]
    exact mul_le_mul_of_nonneg_left aux_sym_10718 (by positivity)
  have aux_sym_421 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) ≤ Z ^ 7 * Z ^ j := by
    have h_step_33036 : Z ^ 7 * Z ^ j = Z * (Z ^ 5 * (Z * Z ^ j)) := by ring
    have aux_sym_8291 : 2 * Z ^ 5 * (Z * Z ^ j) + 2 * Z ^ 5 * (((k : ℝ) + 9) * (Z * Z ^ j)) =
        (2 * ((k : ℝ) + 10)) * (Z ^ 5 * (Z * Z ^ j)) := by ring
    rw [h_step_33036, aux_sym_8291]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_9160 : Z ^ 7 * Z ^ j * x ≤ h := by
    have aux_sym_5336 : Z ^ 7 * Z ^ j * x ≤ Z ^ 7 * Z ^ j * Z := mul_le_mul_of_nonneg_left h_step_48475 (by positivity)
    have aux_sym_5555 : Z ^ 7 * Z ^ j * Z = Z ^ (j + 8) := by ring
    have aux_sym_3657 : Z ^ (j + 8) ≤ Z ^ (10 * (k + j) + 100) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    linarith
  have hsum : ρ * (aux_sym_9065 * (Z + 1)) + 0 + 2 * aux_sym_9065 * N * ℓ ≤ Z ^ 7 * Z ^ j := by linarith
  exact (mul_le_mul_of_nonneg_right hsum hxpos.le).trans aux_sym_9160

theorem aux_le_lem_87 {aux_sym_9065 T e δ' : ℝ} (h_step_35407 : 0 ≤ aux_sym_9065) (hT : 0 < T) (he : e = (24 * (aux_sym_9065 + 1) * T)⁻¹) (h_step_41681 : δ' ≤ e) :
    4 * (aux_sym_9065 + 1) * (e + 0 + 5 * δ') ≤ T⁻¹ := by
  have h1 : 24 * (aux_sym_9065 + 1) * e = T⁻¹ := by
    rw [he]
    field_simp
  have h2 : 0 ≤ 4 * (aux_sym_9065 + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (by linarith : e + 0 + 5 * δ' ≤ 6 * e) h2
  linarith

end AuxNs4082

theorem dist_exp_le_lem :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ), AuxNs2909 V → Real.log (Fintype.card Γ) ≤ R.Z →
    ∀ ρ : ℝ≥0, 1 ≤ ρ → (ρ : ℝ) ≤ R.Z → ∀ δ : ℝ, (AuxStruct101.x * (1 + Real.exp (R.Z ^ aux_sym_1105)))⁻¹ ≤ δ → δ ≤ 1 →
    ∃ y : AuxStruct101.w.W.M.F, AuxStruct101.w.IsRat y (R.Z ^ 20) (AuxStruct101.h / AuxStruct101.x) ∧ aux_sym_2804 (aux_sym_10645 y) ≤ δ ∧
      dist y (ρ • aux_sym_9505 AuxStruct101.w.W V) ≤ (R.sc'.T)⁻¹ := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨max 1 (21 * ((aux_sym_10075 : ℝ) + 9)), ?_⟩⟩
  intro AuxStruct101 R hx Γ _ V hV hVc ρ h_step_36804 h_step_3592 δ h_step_19475 hδ1
  have hx1 : 1 ≤ AuxStruct101.x := le_trans (le_max_left _ _) hx
  have hxc : 21 * ((aux_sym_10075 : ℝ) + 9) ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have h_step_34391 : 100 ≤ R.Z := R.aux_sym_5516
  have aux_sym_1266 : 1 ≤ R.Z := by linarith
  have h_step_48475 : AuxStruct101.x ≤ R.Z := by
    have h1 := R.alg_hom_card_fld
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
    have hxa : AuxStruct101.x ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.fld_404])
    have hpos : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hq hpos
    linarith
  have h_step_14040 : 21 * ((aux_sym_10075 : ℝ) + 9) ≤ R.Z := hxc.trans h_step_48475
  have h_step_21815 : 100 ≤ AuxStruct101.w.aux_sym_9065 := AuxStruct101.w.fld_2853.hundred
  have h_step_35407 : 0 ≤ AuxStruct101.w.aux_sym_9065 := by linarith
  have h_step_11638 : AuxStruct101.w.aux_sym_9065 ≤ R.Z := by
    have : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.w.aux_sym_9065 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    exact this.trans R.aux_sym_5715
  have hT : R.sc'.T = R.Z ^ aux_sym_10075 := R.fld_380
  have h_step_41466 : 0 < R.sc'.T := by rw [hT]; positivity
  have h_step_9398 : (1 : ℝ) ≤ ρ := by exact_mod_cast h_step_36804
  have h_step_4685 : (0 : ℝ) < ρ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (24 * (AuxStruct101.w.aux_sym_9065 + 1) * R.sc'.T)⁻¹ := ⟨_, rfl⟩
  have h_step_6239 : e = (24 * (AuxStruct101.w.aux_sym_9065 + 1) * R.Z ^ aux_sym_10075)⁻¹ := by rw [he, hT]
  have h_step_1284 : 0 < e := by rw [he]; positivity
  have h_step_38746 : e ≤ 1 := by
    rw [he]
    apply inv_le_one_of_one_le₀
    have h_step_43846 : 1 ≤ 24 * (AuxStruct101.w.aux_sym_9065 + 1) := by linarith
    have aux_sym_9572 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ aux_sym_1266
    exact one_le_mul_of_one_le_of_one_le h_step_43846 aux_sym_9572
  obtain ⟨δ₁, hδ₁⟩ : ∃ d : ℝ, d = e / ρ := ⟨_, rfl⟩
  have h_step_55860 : 0 < δ₁ := by rw [hδ₁]; exact div_pos h_step_1284 h_step_4685
  have h_step_19349 : δ₁ ≤ 1 := by
    rw [hδ₁]
    exact (div_le_self h_step_1284.le h_step_9398).trans h_step_38746
  have hH : aux_sym_4249.aux_sym_1256.H V ≤ R.Z ^ 2 := by
    rw [aux_sym_9833.log_card_eq_lem_8 hV]
    have : R.Z ≤ R.Z ^ 2 := by
      calc R.Z = R.Z ^ 1 := (pow_one _).symm
        _ ≤ R.Z ^ 2 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    linarith
  obtain ⟨y₁, hy₁, hd₁, -⟩ := aux_sym_9833.Field.AuxNs305.dist_log_le_lem_12 AuxStruct101.w hV.1 aux_sym_1266 h_step_55860 h_step_19349 hH
  have h_step_45490 : R.Z / δ₁ ≤ R.Z ^ (aux_sym_10075 + 4) := by
    rw [hδ₁, h_step_6239]
    exact AuxNs4082.aux_le_lem_6667 h_step_34391 h_step_3592 h_step_35407 h_step_11638
  have hL₁ : Real.log (R.Z / δ₁) ≤ ((aux_sym_10075 : ℝ) + 4) * R.Z := by
    have := AuxNs4082.log_le_lem_708 (div_pos (by linarith) h_step_55860) aux_sym_1266 h_step_45490
    push_cast at this
    linarith
  have h_step_34365 : 0 ≤ Real.log (R.Z / δ₁) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_55860]
    linarith
  generalize Real.log (R.Z / δ₁) = L₁ at hy₁ hL₁ h_step_34365
  have hy₂ := hy₁.smul ρ
  have hd₂ : dist (ρ • y₁) (ρ • aux_sym_9505 AuxStruct101.w.W V) ≤ e := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    calc (ρ : ℝ) * dist y₁ (aux_sym_9505 AuxStruct101.w.W V) ≤ ρ * δ₁ := mul_le_mul_of_nonneg_left hd₁ ρ.2
      _ = e := by rw [hδ₁]; field_simp
  have hR1 : 1 ≤ (ρ : ℝ) * (20 * R.Z * (1 + L₁)) := by
    have h_step_41701 : 20 * R.Z ≤ 20 * R.Z * (1 + L₁) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact one_le_mul_of_one_le_of_one_le h_step_9398 (by linarith)
  have h_step_4630 : 0 < δ := lt_of_lt_of_le (by positivity) h_step_19475
  have h_step_9198 : 0 < min δ e := lt_min h_step_4630 h_step_1284
  have h_step_40278 : min δ e ≤ 1 / 4 := by
    have : e ≤ 1 / 4 := by
      rw [he]
      have aux_sym_9572 : 1 ≤ R.sc'.T := by rw [hT]; exact one_le_pow₀ aux_sym_1266
      have h4 : 4 ≤ 24 * (AuxStruct101.w.aux_sym_9065 + 1) * R.sc'.T := by
        have : 4 ≤ 24 * (AuxStruct101.w.aux_sym_9065 + 1) := by linarith
        calc (4 : ℝ) ≤ 24 * (AuxStruct101.w.aux_sym_9065 + 1) := this
          _ ≤ 24 * (AuxStruct101.w.aux_sym_9065 + 1) * R.sc'.T := le_mul_of_one_le_right (by linarith) aux_sym_9572
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    exact (min_le_right _ _).trans this
  have hN : AuxNs3846 ((ρ • aux_sym_9505 AuxStruct101.w.W V) ⊞₂ (0 : AuxStruct101.w.W.M.F)) := by
    rw [aux_sym_10020.aux_sym_4274]
    exact (aux_lem_13361 hV.1).smul ρ
  have hz : AuxStruct101.w.IsRat (0 : AuxStruct101.w.W.M.F) 1 0 := (Ext.IsRat.aux_sym_256 : AuxStruct101.w.IsRat 0 0 0).mono zero_le_one le_rfl
  obtain ⟨u, hu, hu0, hud⟩ :=
    dist_log_le_lem_19 AuxStruct101.w hy₂ hz hR1 le_rfl hN hd₂ (dist_self _).le h_step_9198 h_step_40278
  rw [aux_sym_10020.aux_sym_4274] at hud
  have aux_sym_9796 := AuxNs4082.aux_sym_9024 h_step_34391 h_step_14040 h_step_4685.le h_step_3592 hL₁ h_step_34365
  have aux_sym_6804 : 0 < (ρ : ℝ) * (20 * R.Z * (1 + L₁)) + 1 + 1 := by linarith
  have hL₂ := AuxNs4082.log_le_of_exp_lem_4 aux_sym_6804 aux_sym_9796 h_step_34391 hx1 h_step_48475 h_step_35407 h_step_11638 h_step_6239 h_step_19475 hδ1
  refine ⟨u, hu.mono ?_ ?_, hu0.trans (min_le_left _ _), hud.trans ?_⟩
  · have g1 := mul_le_mul h_step_11638 aux_sym_9796 aux_sym_6804.le (by linarith : (0 : ℝ) ≤ R.Z)
    have g2 : R.Z * R.Z ^ 4 ≤ R.Z ^ 20 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    linarith
  · exact AuxNs4082.aux_sym_33 h_step_34391 hx1 h_step_48475 h_step_35407 h_step_11638 h_step_4685.le h_step_3592 aux_sym_6804.le aux_sym_9796 hL₂ h_step_14040 R.fld_2191
  · exact AuxNs4082.aux_le_lem_87 h_step_35407 h_step_41466 he (min_le_right _ _)

end AuxNs3919

end aux_sym_10207
