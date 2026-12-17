module
public import Proofs.Measure.MeasurePrimeExpDefs
public import Proofs.Measure.MeasureExpLogLe5
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

namespace AuxNs5253

theorem of_nnreal_lem_328 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : AuxNs5949 m a) (hmn : m ≤ n) : AuxNs5949 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end AuxNs5253

theorem exp_log_le_lem_47 (hS : expNnrealDef_4) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : AuxStruct286) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.AuxNs3805 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ AuxNs1240 c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      auxDef_2464 e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := aux_sym_10207.AuxNs204.MeasureExpNs11.nnreal_le_lem_55 hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ h_step_45884 hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, h_step_23329, -, hee, h_step_35702, hτ, h_step_5876, -, -, h_step_20624⟩ := hci w sc g (AuxNs1240.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_step_30515 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have h_step_17208 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_step_18664 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_step_17208 α
  have h_step_8187 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast h_step_17208 α
  have h_step_12739 : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (h_step_18664 α)]
    exact Real.exp_le_exp.mpr (h_step_10179.log_fld_21 α)
  have h_step_13241 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := h_step_10179.fld_374 α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have h_step_21650 : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (h_step_8187 α) (Nat.cast_nonneg _)
  have h_step_32623 : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have aux_sym_5187 : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.aux_sym_5686
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (h_step_12739 α) (h_step_18664 α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have aux_sym_8036 : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos h_step_30515 (h_step_17208 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.AuxNs3805 sc' (K * Q α) (st α)) := fun α =>
    h_step_20624 (st α) (K * Q α) (AuxNs5253.of_nnreal_lem_328 (h_step_10179.aux_sym_3831 α) h_step_10179.depth) (h_step_10179.tiles α) (h_step_10179.le_one α)
      (h_step_21650 α) (h_step_32623 α)
  refine ⟨sc', fun α => K * Q α, aux_sym_8036, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, h_step_35702, hτ, h_step_5876,
    ?_, ?_, ?_⟩
  · rw [h_step_23329]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (h_step_13241 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (h_step_18664 α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h_step_30515 (h_step_17208 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (h_step_32623 α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := h_step_10179.fld_2502 π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end aux_sym_10207.AuxNs124
