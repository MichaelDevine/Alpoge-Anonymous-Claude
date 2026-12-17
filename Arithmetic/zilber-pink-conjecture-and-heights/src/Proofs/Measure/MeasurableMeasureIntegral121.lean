module
public import Proofs.Measure.MeasurableMeasureZmod70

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

def nnrealDef_156 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem eq_of_nnreal_lem_190 {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    nnreal_aux_2 k (nnrealDef_156 l e) = nnrealDef_156 l (nnreal_aux_2 k e) := by
  funext μ
  simp only [nnreal_aux_2, nnrealDef_156]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem eq_of_nnreal_lem_294 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : nnrealDef_156 l e μ / l.toNNReal = e (μ / l) := by
  unfold nnrealDef_156
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_eq_of_nnreal_lem_6 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (nnrealDef_156 l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (nnrealDef_156 l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [nnrealDef_156, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem aux_sym_9584 (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : nnreal_aux_2 k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurable_of_nnreal_lem_10 (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (nnreal_aux_2 k e) := by
  unfold nnreal_aux_2
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem of_nnreal_lem_234 (w : AuxNs1686) {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, aux_sym_706, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, aux_sym_706, hsum.trans he, hP⟩


end AuxNs423
end aux_sym_9833
