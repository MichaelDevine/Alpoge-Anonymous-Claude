module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1920ConvexMeasureLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

namespace MatrixLinearNs2152

theorem convex_measure_exists_lem_366 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : ConvexMeasureNs1910 m a) (hmn : m ≤ n) : ConvexMeasureNs1910 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end MatrixLinearNs2152

theorem convex_measure_exists_lem_182 (hS : IsExpGaloisExistsPred) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : CoreArithmeticNs3364) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.ConvexMeasureNs1206 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ ConvexMeasureNs326 c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      IsConvexMeasureLePred28 e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1920.exp_le_lem_442 hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, h_step_hyp_26376, -, hee, h_step_hyp_40434, hτ, h_step_hyp_6722, -, -, h_step_hyp_23306⟩ := hci w sc g (ConvexMeasureNs326.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have h_ne_zero_hyp_604 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_ne_zero_hyp_604 α
  have h_step_hyp_9322 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast h_ne_zero_hyp_604 α
  have h_mem_hyp_1032 : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (h_lt_hyp_742 α)]
    exact Real.exp_le_exp.mpr (h_closed_hyp_32.log_fld_2 α)
  have h_mem_hyp_1064 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := h_closed_hyp_32.prop_fld_278 α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have h_exp_hyp_66 : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (h_step_hyp_9322 α) (Nat.cast_nonneg _)
  have h_step_hyp_36950 : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have matrix_linear_eq_lem_6442 : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.artin_galois_le_lem_1846
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (h_mem_hyp_1032 α) (h_lt_hyp_742 α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have coeff_ne_zero_of_val_lem : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos h_ideal_norm_ideal_lt_hyp_12 (h_ne_zero_hyp_604 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.ConvexMeasureNs1206 sc' (K * Q α) (st α)) := fun α =>
    h_step_hyp_23306 (st α) (K * Q α) (MatrixLinearNs2152.convex_measure_exists_lem_366 (h_closed_hyp_32.convex_measure_eq_lem_2594 α) h_closed_hyp_32.depth) (h_closed_hyp_32.tiles α) (h_closed_hyp_32.le_one α)
      (h_exp_hyp_66 α) (h_step_hyp_36950 α)
  refine ⟨sc', fun α => K * Q α, coeff_ne_zero_of_val_lem, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, h_step_hyp_40434, hτ, h_step_hyp_6722,
    ?_, ?_, ?_⟩
  · rw [h_step_hyp_26376]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (h_mem_hyp_1064 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (h_lt_hyp_742 α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos h_ideal_norm_ideal_lt_hyp_12 (h_ne_zero_hyp_604 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (h_step_hyp_36950 α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := h_closed_hyp_32.val_fld_5682 π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end ArtinDedekindLSeries.PolynomialRingsNs34
