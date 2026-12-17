module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureExp13

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797.ExpLogNs3

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem aux_le_lem_535 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → aux_sym_2427) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.AuxNs3805 sc Q ((b α).aux_sym_3831 h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em hy α Q _ h_step_48140 hQq
  have hS := hy.aux_sym_4392
  have hst := hy.step
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hη : 0 < η := hst.aux_sym_10092
  have aux_sym_600 : η ≤ 1 / 50 := by linarith [hst.aux_sym_6187]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 c) hS.fld_2143
  have h_step_36435 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_36435 aux_sym_9572
  have hΘ : 100 ≤ Θ := hst.ge
  have h_step_7507 : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have h_step_32201 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have h_step_50534 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_step_49918 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have aux_sym_7601 : Θ ≤ sc.T := by nlinarith
  have aux_sym_6142 : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.fld_2185
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.log_fld_25 α
  obtain ⟨hsr, h_step_22516, h_step_23016, -⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 (b α) hb hh hη aux_sym_600
  set g := aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have aux_sym_4735 : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg aux_sym_6142 hη.le)
      _ = 1 := Real.exp_zero
  have h_step_33375 : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.aux_sym_4968 (Real.exp_pos _).le
  have h_step_49034 : 0 < g.β := g.fld_2271
  have h_step_51269 : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left aux_sym_4735 hh.le
      _ = h := mul_one h
  have h_step_26951 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left h_step_33375 hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have h_step_50538 : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := h_step_26951
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left aux_sym_7601 h_step_49034.le
      _ = sc.T * g.β := mul_comm _ _
  have h_step_45884 : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le
  have h_step_40652 : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) h_step_45884 cF).trans (pow_le_pow_right₀ h_step_17128 (by omega))
  have h_step_43404 : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have h_step_3248 : 0 ≤ k₁ - k₀ := by have := hy.fld_2185; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg h_step_3248
    exact_mod_cast h1
  have h_step_40266 : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have aux_sym_7560 := Real.log_two_lt_d9
  have h_step_24669 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_step_44619 : (k₁ : ℝ) ≤ Θ + 1 := by
    have aux_sym_2075 : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have h_step_18996 : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right h_step_40266 hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.aux_sym_6187]
  have h_step_47869 : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.aux_sym_4968]
  have h_step_23627 : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right h_step_47869 (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have h_step_2236 : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have h_step_38017 : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h_step_18996
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.aux_sym_4968 (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have h_step_49283 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left aux_sym_7601 (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
        _ ≤ h := hS.fld_2143
        _ ≤ g.β * Θ := h_step_26951
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : aux_sym_4585 cF sc g sc.T := by
    refine ⟨h_step_2236, h_step_38017, h_step_49283, h_step_40652.trans hS.aux_sym_4805, h_step_40652.trans hS.fld_1990, hS.fld_1650, ?_, hS.aux_sym_3345⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.fld_2550
    rw [inv_eq_one_div, div_le_iff₀ h_step_49034]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left h_step_50538 (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have h_step_17038 : AuxNs5949 sc.n ((b α).aux_sym_3831 h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨aux_sym_7730, h_step_50477⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    have h_step_40926 : sc.lo ≤ sc.Y := ((sc.aux_sym_7862 aux_sym_7730 h_step_50477).1).trans (sc.aux_sym_7862 aux_sym_7730 h_step_50477).2
    have h_step_54627 : 0 ≤ sc.lo := le_trans (by positivity) hS.aux_sym_4805
    exact pow_nonneg (h_step_54627.trans h_step_40926) _
  have h_step_30366 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left h_step_40652 hY).trans (hy.fld_2730.trans h_step_48140)
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_step_6634 : Real.log Q ≤ sc.T :=
    ((Real.log_le_log h_step_17208 hQq).trans hy.log_fld_15).trans aux_sym_7601
  exact hF w sc g hW (h_step_40652.trans hS.fld_2759) hS.aux_sym_3761 hτ ((b α).aux_sym_3831 h η) Q h_step_17038 h_step_23016 h_step_22516 h_step_30366 h_step_6634

end aux_sym_10207.AuxNs259.aux_sym_6797.ExpLogNs3
