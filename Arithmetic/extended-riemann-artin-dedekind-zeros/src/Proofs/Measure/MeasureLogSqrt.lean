module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.General.LogSqrtLe4
public import Proofs.General.LogSqrtLe19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.AuxNs4877

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

def logSqrtDef (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def sqrtDef_27 (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def aux_decl_633 (aux_sym_5538 T S M β n z t L D W ε h_step_52082 h_step_11684 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (h_step_52082 + h_step_11684 ^ 2 / (2 * S ^ 10)) + aux_sym_5538 * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    sqrtDef_27 S (3 * z * M) +
    2000 * (R + logSqrtDef T S (3 * z * M) + 4) * Real.log (32 * (R + logSqrtDef T S (3 * z * M) + 4) * T)

theorem log_sqrt_le_lem_6 (aux_sym_5538 : ℝ) (aux_sym_7773 : 0 < aux_sym_5538) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ),
    aux_sym_7899 c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W h_step_52082 h_step_11684 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      h_step_52082 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ h_step_11684 → h_step_11684 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      aux_decl_633 aux_sym_5538 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expDef_80 sc g) L D W ε h_step_52082 h_step_11684 o R ≤
        2 * g.β * sc.T ∧
      aux_decl_633 aux_sym_5538 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expDef_80 sc g) L D W ε h_step_52082 h_step_11684 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈aux_sym_5538⌉₊ + 40, fun c hc sc g S z h_step_8966 σ _ N a q Ω hF hcard R D o ε L W h_step_52082 h_step_11684 hR1 hRT hD0 h_step_28697
    h_step_6475 ho hε0 aux_sym_3785 h_step_14704 hL hW h_step_55401 h_step_23350 h_step_29079 => ?_⟩
  obtain ⟨⟨-, -⟩, h_step_36235⟩ := h_step_8966.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_3860 : sc.T ^ c ≤ g.β := h_step_36235.2.2.1
  have h_step_45916 : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos h_step_45916 (by linarith)) c) h_step_36235.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2)
  have aux_sym_2439 : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos h_step_45916 (by linarith)) c)) (hF.aux_sym_1787 α)
  have aux_sym_5980 : 0 < q α := by exact_mod_cast aux_sym_2439
  have h_step_54887 : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.fld_1795 α) aux_sym_5980
  have h_step_5398 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) h_step_54887) (hF.fld_1244 α)
  have h_step_43530 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.aux_sym_5686]
  have aux_sym_1439 : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) h_step_43530
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) h_step_5398
      _ ≤ z := hF.log_fld_15 α
  have hcR : ((10 ^ 6 + ⌈aux_sym_5538⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have h_step_397 : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈aux_sym_5538⌉₊ : (0 : ℝ) ≤ ⌈aux_sym_5538⌉₊)]
  have h_step_3067 : z ≤ S := h_step_8966.aux_sym_7790
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) h_step_8966.fld_767
  have h_step_49283 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_3860
  have hCS : aux_sym_5538 ≤ S := by linarith [Nat.le_ceil aux_sym_5538]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have h_step_32069 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.aux_sym_3267
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le h_step_32069 hN1
  have h_step_26114 : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.aux_sym_9794 (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have hnz : (sc.n : ℝ) ≤ z := h_step_8966.aux_sym_9024
  have aux_sym_9449 : 0 ≤ expDef_80 sc g := by unfold expDef_80; positivity
  have ht : expDef_80 sc g ≤ 2 * sc.n * g.β := by
    unfold expDef_80
    have := mul_le_mul_of_nonneg_left h_step_8966.aux_sym_4968 (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨h_step_37206, h1, h2⟩ := LogSqrtNs10.log_sqrt_le_lem_46 h_step_397 h_step_3067 hST hM1 h_step_26114 hR1 hRT
  have h4 := AuxNs4077.aux_sym_3638 (C := aux_sym_5538) (D := D) (h_step_52082 := h_step_52082) aux_sym_7773 hCS h_step_397 h_step_3067 hST h_step_49283 hM1 hn1 hnz aux_sym_9449 ht
    h_step_14704 hL hW hε0 aux_sym_3785 h_step_6475 ho h_step_55401 h_step_23350 h_step_29079 hR1 h_step_37206 h1
  have h_step_6129 : aux_decl_633 aux_sym_5538 sc.T S M g.β sc.n z (expDef_80 sc g) L D W ε h_step_52082 h_step_11684 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, h_step_6129⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have h_step_40006 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have aux_sym_2784 : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [h_step_40006, ← pow_mul]; exact hST
  have h_step_21005 : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have h_step_42392 : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have aux_sym_10234 : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h_step_15333 : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) h_step_3067 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul h_step_26114 h_step_42392 (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 aux_sym_2784 (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := h_step_40006
  have hb := mul_le_mul_of_nonneg_left hMb h_step_45916.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end aux_sym_10207.AuxNs4588.AuxNs4877
