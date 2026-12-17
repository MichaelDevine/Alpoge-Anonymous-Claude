module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogNnreal3
public import Proofs.General.ExpLogSqrt5
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodDistEq4
public import Proofs.Measure.MeasureZmodPrimeNeZero
public import Proofs.Topology.FilterExpLog15
public import Proofs.Finset.ExpLogNnrealLe6


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206.FilterExpNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem aux_le_lem_10524 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ),
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), ∀ α, ZmodNnrealStruct (ζ α) := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem hH
  refine ⟨aux_sym_6769, fun ce hce => ⟨max aux_sym_6769 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W _ hW h_step_31419
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_max_left _ _) hc
  have aux_sym_514 : 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_13744 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 aux_sym_514).trans hS.fld_2450
  have aux_sym_7601 : Θ ≤ sc.T / 4 := by nlinarith
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T := by nlinarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, h_step_49283, -⟩ := hS.wide
  have h_step_10953 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T :=
    one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have he : sc.e ≤ (sc.T ^ aux_sym_6769)⁻¹ := by
    rw [hS.aux_sym_4392.aux_sym_3761]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hce)
  have hG : ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ aux_sym_6769 ≤ sc.G :=
    (pow_le_pow_right₀ h_step_45884 h_step_43568).trans hS.aux_sym_8111
  have h_step_12146 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.aux_sym_4997]
  have aux_sym_1930 : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 h_step_12146).ne'
  obtain ⟨q₀, hq₀, h_step_1242, h_step_20304⟩ := Nat.exists_prime_lt_and_le_two_mul _ aux_sym_1930
  have h_step_439 : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_step_1242
    linarith
  have h_step_48296 : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast h_step_20304
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have h_step_21241 : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.fld_2933 (by norm_num)
  have h_step_29171 : Θ ≤ sc.T / 100 := by nlinarith
  have h_step_26731 : (q₀ : ℝ) ≤ sc.T := by linarith
  have h_step_17156 : (q₀ : ℝ) ≤ 16 / ε :=
    h_step_48296.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have aux_sym_4200 : Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := FilterExpNs3.exp_le_of_log_lem_13 hS.hη hS.aux_sym_600 hε0 hS.aux_sym_4997 hS.log_fld_28 hS.aux_sym_9750
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) aux_sym_2708
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul h_step_439 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ aux_sym_6769 ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_17156 m
    have h2 : sc.T ^ aux_sym_6769 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 h_step_43568
    calc (q₀ : ℝ) ^ m * sc.T ^ aux_sym_6769 ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos aux_sym_4786 _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have h_step_55837 : Real.log W ≤ sc.T / 4 := by
    have aux_sym_6200 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast h_step_31419)
    linarith [hS.aux_sym_9794]
  have key : ∀ α : AuxStruct196 κ m, ∃ ζ : ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), ZmodNnrealStruct ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      FilterExpNs3.log_le_lem_593 hS.hh hS.hη hS.aux_sym_600 hε0 hS.aux_sym_4997 hS.m_pos hS.log_fld_28 hS.aux_sym_9750 (α.2 : ℕ)
    refine hC w sc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565) ⟨⟨he, hS.fld_1356⟩, aux_sym_9833.AuxNs3631.aux_lem_15531 hS.wide h_step_43568⟩ hG
      q₀ hq₀ h_step_26731 0 (kl + aux_sym_2565) (zero_add _).le aux_sym_4200 _ m hS.aux_sym_2600 hst hle hon ?_ W hqW h_step_55837
    intro j μ aux_sym_8036
    by_contra hno
    apply aux_sym_8036
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end aux_sym_10207.Base.AuxNs206.FilterExpNs7
