module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureLogNnrealEqZero
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs127

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem of_nnreal_lem_198 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (hT : (100 : ℝ) ≤ sc.T)
    (h_step_45884 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : AuxNs5511 c' sc g e st m l L q₀ N Q H) :
    AuxNs5511 c sc g e st m l L q₀ N Q H := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_54648 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hcc
  refine { h with aux_sym_3267 := fun α => ?_, fld_374 := fun α => ?_, fld_981 := fun α => ?_, fld_2502 := fun π => ?_ }
  · have h1 := h.aux_sym_3267 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.fld_374 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.fld_981 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.fld_2502 π
    have hH : 0 ≤ H := le_trans zero_le_one h.aux_sym_6723
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem aux_lem_14300 {c : ℕ} (hc : 1 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_step_45884 : Real.log (g.β * sc.T) ≤ Θ) (h_step_55190 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    linarith
  have h_step_17974 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_step_49552, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.aux_le_lem_5434
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_561
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha aux_sym_4939) aux_sym_9572
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem aux_le_lem_1451 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem aux_le_lem_3577 (w : aux_sym_9833.AuxNs1686) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * aux_sym_6129 f C - a ^ 2 * aux_sym_2804 C ^ 2 ≤ aux_sym_2804 f ^ 2 := by
  have h1 : aux_sym_6129 f C ≤ aux_sym_2804 f * aux_sym_2804 C := le_trans (le_abs_self _) (aux_le_lem_2748 f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (aux_sym_2804 f - a * aux_sym_2804 C)]

theorem dist_le_lem_198 (w : aux_sym_9833.AuxNs1686) (x y : w.A.M.F) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  have h1 := dist_lem x y
  have h2 := (abs_le.1 (aux_le_lem_2748 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := aux_sym_6881 x
  have h5 := aux_sym_6881 y
  nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y - dist x y), sq_nonneg (aux_sym_2804 x - aux_sym_2804 y + dist x y)]

theorem log_card_le_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (aux_sym_5838.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (aux_sym_5838.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end aux_sym_10207.AuxNs124.MeasureZmodNs127
