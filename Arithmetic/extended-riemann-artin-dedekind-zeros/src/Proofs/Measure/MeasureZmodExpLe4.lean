module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodPrimeLe51
public import Proofs.Finset.LogNnrealFinsetLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_log_le_lem_9 (hH : expNnrealDef_4) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1), AuxNs2909 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.auxDef_10495 (Q j) (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (finsetProdDef_17 Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (finsetProdDef_17 Q A α) := by
  obtain ⟨c0, hc0⟩ := zmod_log_le_lem_11 hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' h_step_39069 hch
  have h_step_39290 : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have h_step_8279 : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_39070 := hm.fld_935
  have h_step_4953 : (100 : ℝ) ≤ S := h_step_39070.trans hm.aux_sym_7790
  have aux_sym_2784 : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) h_step_8279).trans hm.fld_767
  have h_step_21241 : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) h_step_4953 4).trans aux_sym_2784
  have aux_sym_2979 : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at h_step_21241 ⊢; linarith
  have hr := hm.aux_sym_7415
  simp only [AuxNs1240, aux_sym_4585] at hr
  have h_step_45884 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_45884
  have aux_sym_2708 : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have h_step_38748 : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have h_step_10886 : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := aux_sym_2784
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt h_step_10886)
    have h_step_55569 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 aux_sym_4786
    have h_step_8625 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos h_step_55569
      rw [Real.log_sqrt aux_sym_4786.le] at h1
      linarith
    have hss := Real.mul_self_sqrt aux_sym_4786.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left h_step_8625 (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize h_step_24134 : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← h_step_24134]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ finsetDef_75 (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1),
        AuxNs2909 (fun ω k => X k ω) →
        N * ∑ α ∈ A, integralNnrealFinsetDef_5 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.auxDef_10495 P (w.zmodNnrealDef_11 N J X) (w.aux_decl_8 N (expDef_80 sc g) Ω P A X) :=
    fun A Ps hPs h_step_42243 => hc0 c' h_step_39290 w hw sc g S z hm σ N a q Ω hfr J A Ps hPs h_step_42243
  obtain ⟨m, Q, h_step_52168, aux_sym_9899⟩ := LogNnrealNs5.aux_lem_6996 ch sc.T u z S q q' _ aux_sym_4786 aux_sym_2708 hu h_step_39069
    hfr.log_fld_15 hm.aux_sym_7790 h_step_38748 (fun E hE => log_sum_le_of_finset_lem_44 aux_sym_2979 E hE) hG
  have h_step_12739 : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => LogNnrealNs5.aux_le_lem_1433 aux_sym_4786.le (h_step_52168.mem j)
  have h_step_6634 : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => aux_sym_2708.trans (Real.log_le_log (by linarith) (h_step_12739 j).1)
  have h_step_26381 := LogNnrealNs5.log_le_of_finset_lem aux_sym_4786.le hu h_step_39069 hfr.log_fld_15 (by linarith)
    (fun j => (h_step_12739 j).2) h_step_52168.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = LogNnrealNs5.pp Q j :=
    LogNnrealNs5.finset_prod_lt_lem_6 Q
  refine ⟨m, Q, fun j => LogNnrealNs5.aux_sym_6836 ch sc.T u q q' Q j, ?_, h_step_52168.inj, h_step_12739, ?_,
    fun j => ?_, h_step_52168.aux_sym_5421, ?_⟩
  · have := LogNnrealNs5.log_le_lem_28 Q h_step_6634 m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (LogNnrealNs5.pp Q m) := by
      rw [LogNnrealNs5.prod_eq_lem_147 Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [LogNnrealNs5.aux_sym_6836, Finset.mem_filter, hpp]
  · intro α hα
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have h_step_53183 : (0 : ℝ) < q' α := by exact_mod_cast h_step_39069 α
    have hu0 : 0 < u := by linarith
    have h_step_6425 : ∃ j, ¬ ((LogNnrealNs5.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, aux_sym_9899 α hα⟩
    have hk : ¬ ((LogNnrealNs5.pp Q (Nat.find h_step_6425) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec h_step_6425
    have aux_sym_9143 : Nat.find h_step_6425 ≤ m := Nat.find_min' h_step_6425 (aux_sym_9899 α hα)
    have hlt : ∀ j < Nat.find h_step_6425, (LogNnrealNs5.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min h_step_6425 hj)
    have hanti : ∀ i j, i ≤ j → (LogNnrealNs5.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (LogNnrealNs5.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij h_step_28428 =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast LogNnrealNs5.aux_le_lem_5303 Q hij) aux_sym_4786.le) h_step_53183.le) hu0.le) h_step_28428
    generalize Nat.find h_step_6425 = k at hk aux_sym_9143 hlt
    have aux_sym_8200 : finsetProdDef_17 Q (fun j => LogNnrealNs5.aux_sym_6836 ch sc.T u q q' Q j) α =
        LogNnrealNs5.pp Q k := by
      unfold finsetProdDef_17 LogNnrealNs5.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LogNnrealNs5.aux_sym_6836, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [aux_sym_8200]
    have hp0 : (0 : ℝ) < LogNnrealNs5.pp Q k := by exact_mod_cast LogNnrealNs5.aux_lt_lem_950 Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with aux_sym_6142 | aux_sym_6142
      · subst aux_sym_6142
        simpa [LogNnrealNs5.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := LogNnrealNs5.aux_eq_lem_3536 Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel aux_sym_6142] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ LogNnrealNs5.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h_step_12739 _).2 hp1) h_step_53183.le) hu0.le) hF
    · push_neg at hk
      have aux_sym_5417 := Real.log_lt_log aux_sym_2439 hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 aux_sym_4786) h_step_53183).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 aux_sym_4786).ne' h_step_53183.ne', Real.log_mul hp0.ne' aux_sym_4786.ne', ← h_step_24134,
        Real.log_pow] at aux_sym_5417
      have h_step_49283 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_10953)
      push_cast at aux_sym_5417
      linarith

end aux_sym_10207
