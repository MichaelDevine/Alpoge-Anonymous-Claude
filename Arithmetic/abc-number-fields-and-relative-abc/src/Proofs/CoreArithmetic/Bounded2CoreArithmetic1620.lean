import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086)

variable {A : ConvexMeasureReductionNs} {n : ℕ}

private theorem core_arithmetic_prop_lem_1620 (h_step_hyp_55342 : IsCoreArithmeticEqPred2042) (h_step_hyp_24776 : IsCoreArithmeticMemPred48) (S : CoreArithmeticNs106 A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → convexMeasureDef_52} {w : σ → 𝒜 → A.CoreArithmeticNs16}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.MatrixLinearCommNs Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.MatrixLinearCommNs Z w a y e' p' m' := by
  classical
  exact (h_step_hyp_55342 S).mono h hm fun P hP hR =>
    (h_step_hyp_24776 S P Z w a y e p hP hR).sum_ne_zero_of_abs_lem y e' p' (by simpa using he) hp

private theorem core_arithmetic_prop_lem_2796 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.ConvexMeasureNs4 R D y) (hD : D ≤ D') :
    A.ConvexMeasureNs4 R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem core_arithmetic_le_lem_816 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have h_eq_hyp_3954 : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) h_eq_hyp_3954

private theorem core_arithmetic_le_lem_5562 {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (matrix_eq_zero_lem_168 : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have h_lt_hyp_1466 : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le matrix_eq_zero_lem_168
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := matrix_eq_zero_lem_168
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add h_lt_hyp_1466, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem core_arithmetic_le_lem_5300 {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (matrix_eq_zero_lem_168 : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (h_lt_hyp_1466 : 0 ≤ J) : t ^ 49 ≤ J := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have h_le_hyp_4540 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := matrix_eq_zero_lem_168
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one h_lt_hyp_1466 (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) core_arithmetic_eq_lem_1284]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := h_le_hyp_4540
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem core_arithmetic_le_lem_6552 {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem core_arithmetic_le_lem_2984 {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (core_arithmetic_eq_lem_15176 : 0 ≤ v) (matrix_eq_zero_lem_168 : 0 ≤ J) (h_le_hyp_5262 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have polynomial_rings_eq_lem_1442 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h_le_hyp_11880 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have h_le_hyp_872 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem core_arithmetic_le_lem_2122 {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (core_arithmetic_eq_lem_15176 : v * q ^ 95 ≤ u)
    (abs_sum_le_lem_246 : 0 ≤ v) (matrix_eq_zero_lem_168 : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have polynomial_rings_eq_lem_1442 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem core_arithmetic_prop_lem_2188 (j : Fin n) :
    (coreArithmeticDef_992 (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [coreArithmeticDef_992, Pi.single_apply, Fin.ext_iff]

theorem core_arithmetic_eq_lem_25808 : IsCoreArithmeticEqPred2318 := by
  intro h_step_hyp_55342 h_step_hyp_14620 h_step_hyp_24776 h_step_hyp_52974 h_step_hyp_9402 h_le_hyp_15198 h_step_hyp_30178 h_exists_hyp_322 h_step_hyp_14164 A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := h_step_hyp_30178 hP
  have hB := h_exists_hyp_322 hP
  have hF := h_step_hyp_14164 hP
  have hpb := h_le_hyp_15198 hP
  have h_le_hyp_14782 : 100 ≤ Q := hP.par.prop_fld_278.1
  have h_le_hyp_4534 : n ≤ Q := hP.par.prop_fld_278.2.2.1
  have h_le_hyp_2052 : 8 ≤ V := hP.par.prop_fld_278.2.2.2.1
  have h_le_hyp_10380 : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have h_mem_hyp_3442 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have h_le_hyp_11972 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_le_hyp_14782
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast h_le_hyp_2052
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_hyp_10380
    exact_mod_cast this
  have val_fld_4958 : (1 : ℝ) ≤ U := (one_le_pow₀ polynomial_rings_eq_lem_774).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) h_le_hyp_10380
    exact_mod_cast this
  have h_step_hyp_20084 : 0 ≤ logDef_62 A.F := hP.par.size.2.1
  have h_le_hyp_8228 : 0 ≤ finrankLogDef_16 A.F := (h_step_hyp_14620 (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ coreArithmeticDef_722 A.F n := by unfold coreArithmeticDef_722; positivity
  have hsum : (Q : ℝ) ^ 100 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) ≤ J :=
    hP.par.size.2.2.2
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have h_le_hyp_1622 : t ^ 49 ≤ J :=
    core_arithmetic_le_lem_5300 val_fld_4958 hP.par.prop_fld_278.2.2.2.2 hpb.1 hpb.2.1 h_lt_hyp_1466
  have h_le_hyp_4366 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)).trans hU)).trans
      ((le_self_pow₀ val_fld_4958 (by norm_num)).trans hP.par.prop_fld_278.2.2.2.2)
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_le_hyp_2336 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
      _ ≤ t := hP.par.prop_fld_278.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
      _ ≤ J := h_le_hyp_1622
  have polynomial_rings_eq_lem_2624 : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
      _ ≤ J := h_le_hyp_1622
  have h_le_hyp_9574 : finrankLogDef_16 A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc finrankLogDef_16 A.F * (Q : ℝ) ^ 13 ≤ (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have h_le_hyp_5262 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize h_step_hyp_41566 => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + cardDef_2 (coreArithmeticDef_2936 S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [cardDef_2, coreArithmeticDef_2936]
    have h_step_hyp_56900 : ConvexMeasureNs2086 W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ h_step_hyp_41566
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have h_le_hyp_7376 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans h_le_hyp_4534
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have h_le_hyp_9852 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) (hq.trans (le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)))
      have h_step_hyp_19170 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) (hq.trans (le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num)))
      have h_step_hyp_1844 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have matrix_linear_eq_zero_lem_1390 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (expDef_8 S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have h_step_hyp_33992 : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (expDef_8 S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (expDef_8 S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_le_hyp_11972
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with h_step_hyp_53444
      have hS := h_step_hyp_9402 (expDef_8 S V U J t) hL G _ hF (fun I => (Ω.mon I : A.CoreArithmeticNs16))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz h_step_hyp_33992 ((j : ℕ) + 1) hj
      unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at hS
      rw [core_arithmetic_prop_lem_2188] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W h_step_hyp_56900
      have h_le_hyp_2026 : c * V * Q ^ 95 ≤ U :=
        core_arithmetic_le_lem_6552 h_le_hyp_14782 hj h_le_hyp_4534 (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast h_le_hyp_2026
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ polynomial_rings_eq_lem_774)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have h_le_hyp_11738 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast h_le_hyp_4534) 5
      have h_le_hyp_8546 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ polynomial_rings_eq_lem_774
      have hX1 : (n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n ≤
          3 * (Q : ℝ) ^ 5 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right h_le_hyp_11738 h_step_hyp_20084
        have h2 := le_mul_of_one_le_left h_le_hyp_8228 h_le_hyp_8546
        have h3 := le_mul_of_one_le_left hfg h_le_hyp_8546
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * logDef_62 A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) =
          3 * ((Q : ℝ) ^ 5 * logDef_62 A.F) + 3 * ((Q : ℝ) ^ 5 * finrankLogDef_16 A.F) +
            3 * ((Q : ℝ) ^ 5 * coreArithmeticDef_722 A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, core_arithmetic_prop_lem_2796 hy1 ?_, ?_⟩
      · have key := core_arithmetic_le_lem_2984 (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n)
          hq val_fld_4958 hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_lt_hyp_1466 h_le_hyp_5262 hL.lam.2.2 ha0 h_le_hyp_7376 hX
        rw [Nat.cast_succ]
        exact key
      · exact core_arithmetic_prop_lem_1620 h_step_hyp_55342 h_step_hyp_24776 S hy2 (core_arithmetic_le_lem_816 polynomial_rings_eq_lem_774 hU (NNReal.coe_nonneg _) hcU)
          le_rfl (core_arithmetic_le_lem_5562 polynomial_rings_eq_lem_774 hU h_le_hyp_2336 hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (h_step_hyp_52974 _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((h_step_hyp_52974 _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (coreArithmeticDef_2936 S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [sum_eq_lem_32, CoreArithmeticNs104.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.CoreArithmeticNs16) else 0) * (v x : A.CoreArithmeticNs16)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W h_step_hyp_56900
      refine ⟨y, core_arithmetic_prop_lem_2796 hy1 ?_, core_arithmetic_prop_lem_1620 h_step_hyp_55342 h_step_hyp_24776 S hy2 ?_ le_rfl ?_⟩
      · exact core_arithmetic_le_lem_2122 polynomial_rings_eq_lem_774 val_fld_4958 hVU (by linarith) h_lt_hyp_1466
          (mul_nonneg (mul_nonneg ha0 h_le_hyp_5262) (sq_nonneg t))
      · exact core_arithmetic_le_lem_816 polynomial_rings_eq_lem_774 hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using val_fld_4958)
      · exact core_arithmetic_le_lem_5562 polynomial_rings_eq_lem_774 hU h_le_hyp_2336 (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using val_fld_4958)
  · refine ⟨1, fun l => (Ω.val_fld_6678 (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (h_step_hyp_14620 (F := A.F) 0 0).2.2.2.2.2.2.1 1 J h_lt_hyp_1466 (by simpa using Real.one_le_exp h_lt_hyp_1466)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.val_fld_6678 (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact h_le_hyp_9574

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
