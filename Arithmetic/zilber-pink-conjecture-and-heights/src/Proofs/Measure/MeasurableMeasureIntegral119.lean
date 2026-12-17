module
public import Proofs.Measure.MeasurableMeasureIntegrableNeZero4
public import Proofs.Measure.MeasurableMeasureIntegral121
public import Proofs.General.LogSqrtLe20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs423
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_7443 (w : AuxNs1686) (ω : AuxNs26) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => e (μ / l)) (fun _ => q) B err

def AuxNs3714 (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem AuxNs3714.nnreal_aux_2 {l : ℝ} {e : ℝ → ℝ≥0} (h : AuxNs3714 l e) (k : ℕ) : AuxNs3714 l (nnreal_aux_2 k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_of_nnreal_lem_10 k hm, fun x => (aux_sym_9584 k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (aux_sym_9584 k e x)).trans (hx x hx0), fun x aux_sym_8036 => hs x ?_⟩
  intro h0
  apply aux_sym_8036
  exact le_antisymm ((aux_sym_9584 k e x).trans h0.le) (by positivity)

theorem AuxNs3714.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : AuxNs3714 l e) (k n : ℕ) :
    AuxNs3714 l ((aux_sym_9833.nnreal_aux_2 k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.nnreal_aux_2 k)

theorem integral_log_le_lem_2 : ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    AuxNs6363 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → AuxNs3714 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    auxDef_7443 w ω S l e q₀ B err →
    auxDef_7443 w ω S l (nnreal_aux_2 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (nnreal_aux_2 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := measurable_integral_ne_zero_lem_2
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl h_step_40934 he h_step_26212 aux_sym_9068 h_step_22207 hb hbL hbq hq hB
    h_step_1806 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have h_step_17229 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, aux_sym_2136⟩ := he
  have h_step_55675 : (fun μ => nnrealDef_156 l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (eq_of_nnreal_lem_294 h_step_17229 e)
  have h_step_21865 : (fun μ => nnreal_aux_2 k (nnrealDef_156 l e) μ / l.toNNReal) = fun μ => nnreal_aux_2 k e (μ / l) := by
    rw [eq_of_nnreal_lem_190 h_step_17229]; exact funext (eq_of_nnreal_lem_294 h_step_17229 _)
  have hmeas : Measurable (nnrealDef_156 l e) := by
    unfold nnrealDef_156
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have aux_sym_7917 : ∀ μ, (nnrealDef_156 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [nnrealDef_156, NNReal.coe_mul, Real.coe_toNNReal l h_step_17229.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_step_53620 : ∀ μ, 0 ≤ μ → (nnrealDef_156 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_step_17229.le)
    simp only [nnrealDef_156, NNReal.coe_mul, Real.coe_toNNReal l h_step_17229.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_step_17229.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, nnrealDef_156 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have aux_sym_8036 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [nnrealDef_156, h0])
    obtain ⟨h1, h2⟩ := aux_sym_2136 _ aux_sym_8036
    constructor
    · exact (div_le_div_iff_of_pos_right h_step_17229).mp h1
    · have := (div_le_iff₀ h_step_17229).mp h2; linarith
  have aux_sym_7472 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_156 l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [h_step_55675]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (nnrealDef_156 l e) hreg hL hLc hS hP hl h_step_40934 hmeas aux_sym_7917 h_step_53620 hsupp h_step_26212 aux_sym_9068 h_step_22207
    hb hbL hbq hq hB h_step_1806 hq₀ aux_sym_7472
  rw [h_step_21865] at h1
  unfold auxDef_7443
  refine of_nnreal_lem_234 w h1 (le_of_eq ?_) le_rfl
  rw [eq_of_nnreal_lem_190 h_step_17229, integral_eq_of_nnreal_lem_6 h_step_17229, integral_eq_of_nnreal_lem_6 h_step_17229]
  field_simp

end AuxNs423
end aux_sym_9833
