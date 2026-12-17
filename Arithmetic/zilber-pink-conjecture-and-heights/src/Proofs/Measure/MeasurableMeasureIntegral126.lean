module
public import Proofs.Measure.MeasurableMeasureIntegrableNeZero5
public import Proofs.Measure.MeasureGaloisNumberField330
public import Proofs.General.LogSqrtLe20
public import Proofs.Measure.MeasurableMeasureIntegral119

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs423

def auxDef_7443 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) (ω : AuxNs26) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => e (μ / l)) β (fun _ => q) B err

theorem integral_log_le_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → aux_sym_899 ^ c ≤ S → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → aux_sym_9833.AuxNs423.AuxNs3714 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ aux_sym_899 ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * aux_sym_899 → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    auxDef_7443 w ω S l e β q₀ B err →
    auxDef_7443 w ω S l (nnreal_aux_2 k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (nnreal_aux_2 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * aux_sym_899 ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := aux_sym_9833.Field.AuxNs305.measurable_integral_ne_zero_lem_2 L
  refine ⟨c, fun w ω β S G aux_sym_899 l B err k b q q₀ _ _ e hreg aux_sym_10160 hL hLc hS hP hl h_step_40934 he h_step_26212 aux_sym_9068 h_step_22207 hb hbL hbq hq hB
    h_step_1806 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have h_step_17229 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, aux_sym_2136⟩ := he
  have h_step_55675 : (fun μ => aux_sym_9833.AuxNs423.nnrealDef_156 l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (aux_sym_9833.AuxNs423.eq_of_nnreal_lem_294 h_step_17229 e)
  have h_step_21865 : (fun μ => nnreal_aux_2 k (aux_sym_9833.AuxNs423.nnrealDef_156 l e) μ / l.toNNReal) = fun μ => nnreal_aux_2 k e (μ / l) := by
    rw [aux_sym_9833.AuxNs423.eq_of_nnreal_lem_190 h_step_17229]; exact funext (aux_sym_9833.AuxNs423.eq_of_nnreal_lem_294 h_step_17229 _)
  have hmeas : Measurable (aux_sym_9833.AuxNs423.nnrealDef_156 l e) := by
    unfold aux_sym_9833.AuxNs423.nnrealDef_156
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have aux_sym_7917 : ∀ μ, (aux_sym_9833.AuxNs423.nnrealDef_156 l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [aux_sym_9833.AuxNs423.nnrealDef_156, NNReal.coe_mul, Real.coe_toNNReal l h_step_17229.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_step_53620 : ∀ μ, 0 ≤ μ → (aux_sym_9833.AuxNs423.nnrealDef_156 l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ h_step_17229.le)
    simp only [aux_sym_9833.AuxNs423.nnrealDef_156, NNReal.coe_mul, Real.coe_toNNReal l h_step_17229.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this h_step_17229.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, aux_sym_9833.AuxNs423.nnrealDef_156 l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have aux_sym_8036 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [aux_sym_9833.AuxNs423.nnrealDef_156, h0])
    obtain ⟨h1, h2⟩ := aux_sym_2136 _ aux_sym_8036
    constructor
    · exact (div_le_div_iff_of_pos_right h_step_17229).mp h1
    · have := (div_le_iff₀ h_step_17229).mp h2; linarith
  have aux_sym_7472 : w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      aux_sym_8013 fun μ => aux_sym_9833.AuxNs423.nnrealDef_156 l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [h_step_55675]; exact h
  have h1 := hc w ω β S G aux_sym_899 l B err k b q q₀ (aux_sym_9833.AuxNs423.nnrealDef_156 l e) hreg aux_sym_10160 hL hLc hS hP hl h_step_40934 hmeas aux_sym_7917 h_step_53620
    hsupp h_step_26212 aux_sym_9068 h_step_22207 hb hbL hbq hq hB h_step_1806 hq₀ aux_sym_7472
  rw [h_step_21865] at h1
  unfold auxDef_7443
  refine aux_sym_9833.Field.AuxNs305.AuxNs423.of_nnreal_lem_234 w h1 (le_of_eq ?_) le_rfl
  rw [aux_sym_9833.AuxNs423.eq_of_nnreal_lem_190 h_step_17229, aux_sym_9833.AuxNs423.integral_eq_of_nnreal_lem_6 h_step_17229, aux_sym_9833.AuxNs423.integral_eq_of_nnreal_lem_6 h_step_17229]
  field_simp

end AuxNs423

end aux_sym_9833.Field.AuxNs305
