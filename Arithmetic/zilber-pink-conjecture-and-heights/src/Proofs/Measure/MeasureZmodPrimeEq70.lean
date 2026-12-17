module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureZmodPrimeEq76

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem AuxNs1686.eq_of_zmod_nnreal_lem (w : AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 (P : ℕ) γ) (h_step_3152 : aux_sym_5666 (P : ℕ) (aux_sym_23 (P : ℕ) γ)) {e : aux_sym_1797 → ZMod (P : ℕ)} (he : AuxNs2909 e) :
    l.toNNReal • w.aux_sym_2265 P (fun μ => aux_sym_23 (P : ℕ) γ μ / l.toNNReal) e = w.zmodNnrealDef_18 P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : aux_sym_23 (P : ℕ) (fun μ => aux_sym_23 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • aux_sym_23 (P : ℕ) γ := by
    funext μ
    unfold aux_sym_23
    by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold AuxNs1686.aux_sym_2265 AuxNs1686.zmodNnrealDef_18
  rw [hcc, (w.digits P).smul h_step_3152 he, (w.core P).eq_of_nnreal_lem_250, smul_smul, mul_inv_cancel₀ hl', one_smul,
    AuxNs413.of_zmod_nnreal_lem_59 (w.digits P) (by omega) h_step_41930 hγ h_step_3152 he]

end aux_sym_9833
