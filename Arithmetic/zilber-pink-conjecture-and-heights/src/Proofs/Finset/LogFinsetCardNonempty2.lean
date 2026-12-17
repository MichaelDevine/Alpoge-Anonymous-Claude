module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

namespace aux_sym_9833
open aux_sym_4249

namespace AuxStruct286
variable (sc : AuxStruct286)

theorem aux_nonempty_lem_47 : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.aux_sym_7409
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem aux_le_lem_6323 : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.aux_nonempty_lem_47
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  exact h7.trans (sc.aux_sym_7862 P hP).2

theorem aux_le_lem_5434 : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.aux_nonempty_lem_47
  exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2

theorem log_le_lem_561 : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.aux_le_lem_6323])]
  have := Real.exp_one_lt_d9
  linarith [sc.aux_le_lem_6323]

theorem log_le_lem_36 : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have hl := sc.log_le_lem_561
  nlinarith [sc.log_fld_46]

theorem aux_le_lem_10431 : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.log_le_lem_561
  nlinarith [sc.log_fld_46]

theorem aux_le_lem_5138 : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have h_step_10118 := sc.aux_le_lem_6323
  have hΛ := sc.ω.fld_258
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.aux_sym_7409, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.aux_sym_8096 P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.aux_sym_7862 P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have aux_sym_10106 : 0 ≤ Real.log sc.Y := by linarith [sc.log_le_lem_561]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 aux_sym_10106 (by linarith)
  nlinarith

theorem log_le_lem_92 : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have h_step_23409 : 0 < sc.G / sc.e := div_pos hG sc.aux_sym_1729
  have hY : 0 < sc.Y := by linarith [sc.aux_le_lem_6323]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.fld_1990.trans sc.aux_le_lem_5138
  have h2 := Real.log_le_log (pow_pos h_step_23409 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.log_le_lem_36]

theorem log_le_lem_726 : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.log_le_lem_92
  have hT : 0 ≤ sc.T := by linarith [sc.aux_sym_5686]
  linarith

end AuxStruct286

theorem log_le_lem_552 {c : ℕ} (hc : 1 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (h : AuxNs1240 c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, h_step_49283, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have h_step_45884 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) aux_sym_9572
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_54648 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_step_17974 (by omega)
  have hle : g.β ≤ sc.Y := h_step_45884.trans (h_step_54648.trans (hlo.trans sc.aux_le_lem_5434))
  exact (Real.log_le_log (by linarith) hle).trans sc.log_le_lem_36

end aux_sym_9833
