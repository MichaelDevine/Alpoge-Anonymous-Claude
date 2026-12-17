import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe10
import Proofs.Weierstrass.WeierstrassPolyAlgHom2
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.F.WeierstrassIntermediateFieldNs2

open aux_sym_8266 aux_sym_8266.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem aux_sym_10327 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_sym_7247 (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_sym_2964 (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_ne_zero_lem_569 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (aux_sym_7247 fr) (aux_sym_10327 fr)

theorem aux_ne_lem_26 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := aux_sym_10327 fr
  have h2 := aux_sym_2964 fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem aux_sym_8209 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem aux_decl_617 (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have aux_sym_6612 := aux_sym_8209 fr 0
  have r1 := aux_sym_8209 fr 1
  have r2 := aux_sym_8209 fr 2
  have h_step_42554 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_step_41701 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_step_35336 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_step_42554 (by linear_combination r1 - aux_sym_6612)
  have h_step_9258 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ h_step_41701 (by linear_combination r2 - aux_sym_6612)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination h_step_9258 - h_step_35336)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have aux_sym_5719 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at h_step_35336; linear_combination h_step_35336
  refine ⟨v2, aux_sym_5719, ?_⟩
  rw [v2, aux_sym_5719] at aux_sym_6612
  linear_combination aux_sym_6612

theorem aux_eq_lem_175 [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, aux_sym_5719, v6⟩ := aux_decl_617 fr
  have h_step_42554 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_step_41701 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h_step_51030 : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination aux_sym_5719 / 2
  have h_step_5270 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have aux_sym_10046 : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, h_step_51030]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, h_step_51030, v6] at h_step_5270
      rw [v2, h_step_51030, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * h_step_5270
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, aux_sym_10046, hΔ]
  unfold Frame.lam
  have h_step_33519 : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one h_step_42554]
  field_simp
  ring

end Frames

theorem aux_le_lem_6559 (a D k M ν aux_sym_1247 aux_sym_6523 R aux_sym_6612 ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (h_step_11217 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (h_step_43334 : k * ν ≤ 1) (aux_sym_7560 : 0 ≤ aux_sym_1247) (h_step_42510 : aux_sym_1247 ≤ aux_sym_6523)
    (h_step_33788 : 1 ≤ aux_sym_6523) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : aux_sym_6612 ≤ D * R)
    (aux_sym_2568 : R ≤ aux_sym_1247 + 24 * ν * (2 * (h + 1) + 20 * aux_sym_1247))
    (aux_sym_4641 : ρ ≤ D * (2 * M + aux_sym_6523 + D * R + D ^ 3 * ((10 * (h + 1) + 50 * aux_sym_6523) / k + M)))
    (hU : h ≤ a * (1 + aux_sym_6612 + ρ)) :
    102 * (h + 1) ≤ k * M * aux_sym_6523 := by
  have aux_sym_6142 : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * aux_sym_6523) / k with aux_sym_5944
  have h_step_1054 : 0 ≤ Z := by positivity
  have h_step_42868 : k * Z = 10 * (h + 1) + 50 * aux_sym_6523 := by rw [aux_sym_5944]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have aux_sym_1531 : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + aux_sym_6612 + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + aux_sym_6523 + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have aux_sym_9222 : D * (2 * M + aux_sym_6523) ≤ D ^ 4 * (2 * M + aux_sym_6523) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have aux_sym_8421 : D * (2 * M + aux_sym_6523 + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + aux_sym_6523) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [aux_sym_8421] at aux_sym_4641
    nlinarith
  have h_step_41509 : 0 ≤ 1 + 2 * R + 3 * M + aux_sym_6523 + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + aux_sym_6523 + Z) := by
    calc h ≤ a * (1 + aux_sym_6612 + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + aux_sym_6523 + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + aux_sym_6523 + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + aux_sym_6523 + Z) := mul_le_mul_of_nonneg_right h_step_11217 h_step_41509
  have h_step_53081 : k * R ≤ k * aux_sym_6523 + 24 * (2 * (h + 1) + 20 * aux_sym_6523) := by
    have s1 : k * R ≤ k * (aux_sym_1247 + 24 * ν * (2 * (h + 1) + 20 * aux_sym_1247)) := mul_le_mul_of_nonneg_left aux_sym_2568 aux_sym_6142.le
    have s2 : k * (aux_sym_1247 + 24 * ν * (2 * (h + 1) + 20 * aux_sym_1247)) = k * aux_sym_1247 + (k * ν) * (24 * (2 * (h + 1) + 20 * aux_sym_1247)) := by ring
    have aux_sym_7098 : (k * ν) * (24 * (2 * (h + 1) + 20 * aux_sym_1247)) ≤ 1 * (24 * (2 * (h + 1) + 20 * aux_sym_1247)) :=
      mul_le_mul_of_nonneg_right h_step_43334 (by positivity)
    have aux_sym_9858 : k * aux_sym_1247 ≤ k * aux_sym_6523 := mul_le_mul_of_nonneg_left h_step_42510 aux_sym_6142.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * aux_sym_6523) + 106 * (h + 1) + 1010 * aux_sym_6523 := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * aux_sym_6523 + k * Z := by linarith
    rw [h_step_42868] at this
    linarith
  have hML : 1 ≤ M * aux_sym_6523 := by nlinarith
  have m1 : M ≤ M * aux_sym_6523 := le_mul_of_one_le_right (by linarith) h_step_33788
  have aux_sym_1112 : aux_sym_6523 ≤ M * aux_sym_6523 := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * aux_sym_6523) ≤ k * (7 * (M * aux_sym_6523)) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142.le
  have h4 : 1024 * (M * aux_sym_6523) ≤ k * (M * aux_sym_6523) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem aux_le_lem_6107 (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.aux_sym_2850 k) ^ 9 ≤ k ^ aux_sym_5336 := by
  unfold Core.aux_sym_2850 aux_sym_5336
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem le_of_log_lem_68 (k : ℕ) (hk : 1024 ≤ k) (hj h aux_sym_6523 : ℝ) (h_step_33788 : 1 ≤ aux_sym_6523)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.aux_sym_2850 k : ℝ) * aux_sym_6523) :
    hj ≤ (k : ℝ) ^ aux_sym_5336 * aux_sym_6523 := by
  have aux_sym_5417 : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have aux_sym_1340 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [aux_sym_1340]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) := by
    have : 1 ≤ Core.aux_sym_2850 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.aux_sym_2850 k : ℝ) with h_step_20107
  have p0 : 1 ≤ k * M * aux_sym_6523 := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * aux_sym_6523) := by linarith
  have p2 : 15 * (k * M * aux_sym_6523) ≤ k * (k * M * aux_sym_6523) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have aux_sym_838 : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ aux_sym_5336 := by
    have : k * (k * Core.aux_sym_2850 k) ≤ k ^ aux_sym_5336 := by
      unfold Core.aux_sym_2850 aux_sym_5336
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [h_step_20107]
    exact_mod_cast this
  calc hj ≤ k * (k * M * aux_sym_6523) := p1.trans p2
    _ = (k * (k * M)) * aux_sym_6523 := by ring
    _ ≤ (k : ℝ) ^ aux_sym_5336 * aux_sym_6523 := mul_le_mul_of_nonneg_right aux_sym_838 (by linarith)

theorem log_le_lem_471 {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end aux_sym_8266.F.WeierstrassIntermediateFieldNs2

namespace aux_sym_8266.F

open aux_sym_8266 aux_sym_8266.F aux_sym_8266.G NumberField IsDedekindDomain

theorem aux_lem_1770 : auxDef_2504 := by
  intro h_step_28428 h_step_37854 A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := aux_le_lem_10062 hA B hd
    have h_step_7190 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have h_step_55044 : AuxNs1802 W N T := ⟨h_step_7190, hT, hσ⟩
    obtain ⟨fr⟩ := aux_lem_22676 K W
    have h1 := h_step_37854 A B hA hU K W N T h_step_55044 hN fr
    have hj := WeierstrassIntermediateFieldNs2.aux_eq_lem_175 fr
    have h2 := aux_lem_33105 K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := h_step_28428 (AlgebraicClosure K) fr.lam (WeierstrassIntermediateFieldNs2.aux_ne_zero_lem_569 fr) (WeierstrassIntermediateFieldNs2.aux_ne_lem_26 fr)
    rw [← hj, h2] at h3
    exact WeierstrassIntermediateFieldNs2.le_of_log_lem_68 _ hk _ _ _ (WeierstrassIntermediateFieldNs2.log_le_lem_471 h_step_7190) h3 h1

theorem aux_lem_20952 : auxDef_4754 := by
  intro h_step_33338 h_step_47486 h_step_27543 aux_sym_2568 aux_sym_4641 A B hA hU K _ _ W _ N T h_step_55044 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := aux_le_lem_10062 hA B hd
  have h_step_7190 : 0 < N := h_step_55044.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  generalize h_step_4589 : aux_sym_2312 A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_33788 := WeierstrassIntermediateFieldNs2.log_le_lem_471 h_step_7190
  have hM : (1 : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) := by
    have : 1 ≤ Core.aux_sym_2850 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = aux_decl_372 fr.lam + 1 := rfl
  have hh := IntermediateFieldNumberFieldNs21.aux_le_lem_7207 fr.lam
  have hK0 : fr.aux_sym_5451 ≠ 0 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_zero_lem_569 fr (congrArg Subtype.val h)
  have hK1 : fr.aux_sym_5451 ≠ 1 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_lem_26 fr (congrArg Subtype.val h)
  let aux_sym_7933 : auxDef_1251 fr.aux_sym_5451 := ⟨fr.aux_sym_5451, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have h_step_44196 : aux_sym_7933 ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have aux_sym_3145 : aux_sym_7933 ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have h_step_40779 := hU (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 h_step_44196 aux_sym_3145
  have aux_sym_8602 : aux_decl_372 aux_sym_7933 = aux_decl_372 fr.lam := by
    have a := aux_lem_33105 (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W) (algebraMap (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W)) aux_sym_7933
    have b := aux_lem_33105 (aux_sym_7328 W) (AlgebraicClosure K) (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)) fr.aux_sym_5451
    have a' : aux_decl_372 fr.aux_sym_5451 = aux_decl_372 aux_sym_7933 := a
    have b' : aux_decl_372 fr.lam = aux_decl_372 fr.aux_sym_5451 := b
    exact (b'.trans a').symm
  rw [aux_sym_8602] at h_step_40779
  have aux_sym_1930 : 1 ≤ Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) := Module.finrank_pos
  have h_step_34630 : Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) ≤ Module.finrank ℚ (aux_sym_7328 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (auxDef_1251 fr.aux_sym_5451).val.toLinearMap) Subtype.val_injective
  have hd' := h_step_33338 K W
  have hfr := h_step_47486 (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W) (algebraMap (auxDef_1251 fr.aux_sym_5451) (aux_sym_7328 W)) aux_sym_7933 h_step_44196 aux_sym_3145
  have hr0 := (h_step_27543 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 h_step_44196 aux_sym_3145).1
  have hR := (h_step_27543 (aux_sym_7328 W) fr.aux_sym_5451 hK0 hK1).1
  have h_step_16127 := aux_sym_2568 K W N T h_step_55044 fr
  have h_step_48382 := aux_sym_4641 K W N T h_step_55044 fr k hk
  rw [hH] at h_step_16127 h_step_48382 ⊢
  have h_step_28823 : (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) * numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 ≤
      (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 := hfr
  generalize Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) = n0 at *
  generalize Module.finrank ℚ (aux_sym_7328 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have h_step_8984 : (1 : ℝ) ≤ n0 := by exact_mod_cast aux_sym_1930
  have h_step_3297 : (n0 : ℝ) ≤ d' := by exact_mod_cast h_step_34630
  have h_step_47154 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases h_step_48382 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.aux_sym_2850 k : ℝ) ≤ (Core.aux_sym_2850 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) h_step_33788
    nlinarith
  · exfalso
    have h1 := WeierstrassIntermediateFieldNs2.aux_le_lem_6107 k hk
    have h2 : (16 * Core.aux_sym_2850 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.aux_sym_2850 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have h_step_11217 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) h_step_3297 B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) h_step_47154 _
      have aux_sym_10146 : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← h_step_4589]; exact Nat.le_ceil _
      have aux_sym_10046 : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have aux_sym_4544 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 aux_sym_10046) (by linarith)
      have aux_sym_6327 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have h_step_43334 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have h_step_30106 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold aux_sym_5336; norm_num)) hN)
        exact_mod_cast this
      have h_step_47642 : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h_step_30106 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 h_step_47642
    have aux_sym_7560 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h_step_42510 : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have h_step_19245 : numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933 ≤ (d' : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 := by nlinarith
    have key := WeierstrassIntermediateFieldNs2.aux_le_lem_6559 (A * (n0 : ℝ) ^ B) d' k (Core.aux_sym_2850 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451) (numberFieldFinrankLogDef_59 (auxDef_1251 fr.aux_sym_5451) aux_sym_7933)
      (numberFieldFinrankLogDef_31 (auxDef_1251 fr.aux_sym_5451)) (aux_decl_372 fr.lam) (by positivity) (by linarith) h_step_11217 hk' hM (by positivity) h_step_43334 aux_sym_7560 h_step_42510
      h_step_33788 hh hR h_step_19245 h_step_16127 h h_step_40779
    have : 0 ≤ aux_decl_372 fr.lam + 1 := by linarith
    linarith

theorem aux_lem_4708 : weierstrassNumberFieldFinrankDef_18 → G.numberFieldFinrankRingHomDef_30 → G.numberFieldFinrankIdealDef_23 → G.aux_sym_5196 → aux_sym_10335 :=
  fun hd hf hr hj _ aux_sym_2568 aux_sym_4641 => aux_lem_1770 hj (aux_lem_20952 hd hf hr aux_sym_2568 aux_sym_4641)

end aux_sym_8266.F
