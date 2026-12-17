module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Topology.FilterExpLogIff
public import Proofs.Measure.MeasureFilterExpLe3
public import Proofs.Measure.MeasurableZmodFilter
public import Proofs.Topology.FilterLogNnrealLe13
public import Proofs.General.ExpLogNnrealLe17
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.General.Nnreal32
public import Proofs.Finset.ExpLogNnrealLe9

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

theorem sqrt_le_lem_59 (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : AuxStruct286) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → aux_sym_7357.aux_decl_302 sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have h_step_54585 : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_step_23845 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_step_23845, Real.rpow_neg_one, div_eq_mul_inv]
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold aux_sym_7357.aux_decl_302
    have h_step_41466 : 0 < Θ ^ c := pow_pos h_step_23845 c
    have h_step_22734 : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos h_step_41466 hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le h_step_36657 (by rw [h_step_22734]; linarith)
  rw [hsplit] at h_step_1806 ⊢
  have aux_sym_6589 : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right aux_sym_6589 (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem aux_decl_171 (hH : aux_sym_9833.expNnrealDef_4) (hT : zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (2 ^ e) ((auxDef_12788 η m α.2).aux_sym_3831 h η),
        Le (zmodFinsetDef_27 𝓔 N (2 ^ e)) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (AuxStruct196 κ m))) := by
  obtain ⟨h_step_47002, aux_sym_7299⟩ := AuxNs1530.log_nnreal_le_lem_51 hH
  obtain ⟨h_step_53793, hL2⟩ := AuxNs1530.log_sqrt_le_lem_76 hH hT
  refine ⟨max h_step_47002 h_step_53793, fun ce hce aux_sym_8737 cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := aux_sym_7299 ce (le_trans (le_max_left _ _) hce) aux_sym_8737
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := AuxNs2827.log_le_lem_182 hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := sqrt_le_lem_59 A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 hE e aux_sym_5406 hlo aux_sym_10764 J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.fld_220) hS.aux_sym_4392.aux_sym_9024)).le
  have h_step_24320 : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_22416 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_27815 : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_3357 : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_8279 : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have h_step_15033 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.aux_sym_1209])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) h_step_15033) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.aux_sym_600]
  obtain ⟨h_step_8739, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ h_step_27815 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS _ hi₀ e aux_sym_10764
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.aux_sym_1209])) hS.fld_2450
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.aux_sym_4392.fld_2143
  have h_step_1831 : (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) aux_sym_5406
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ aux_sym_9572 h_step_8279
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have aux_sym_6390 := hc₁ B x w sc h η ε Θ m κ kl aux_sym_2565 N R (hS.mono hx le_rfl h_step_24320) e q hlo aux_sym_10764 hq₁ hq₂
    (fun _ => aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 _ aux_sym_2565)
      fun i => if i ∈ AuxNs1530.finsetDef_351 η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ aux_sym_2565 then m else 0)
    (fun _ => h_step_8739) (fun _ => J₀) 𝓔 hE h_step_1831
  have L2 := hc₂ B x w sc h η ε Θ m κ kl aux_sym_2565 N R (hS.mono hx le_rfl h_step_22416) _ le_rfl hi₀ e q hlo aux_sym_10764 hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.fld_690]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (AuxStruct196 κ m) := by
    have : 0 < Fintype.card (AuxStruct196 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact aux_lem_29511 (aux_lem_9056 (of_nnreal_lem_453 aux_sym_6390 (5 * m)) L2) (hc₄ _ h_step_3357 sc Θ _ hS.aux_sym_1209 hS.fld_2450 hcard)

end aux_sym_10207.Base
