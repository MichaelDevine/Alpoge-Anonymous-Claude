module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs2966.dist_le_of_nnreal_lem_38 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) {F z p₂ y₂ : h.W.M.F}
    (t ρ : ℝ≥0) (hρ : 0 < ρ) (hF : F.aux_sym_181 = 0) (hz : z.aux_sym_181 = 0) (hp₂ : p₂.aux_sym_181 = 0) (hy₂ : y₂.aux_sym_181 = 0) :
    S.b p₂ (S.aux_sym_344 (t • F)) - S.b y₂ (S.aux_sym_344 (t • F)) ≤
      t * (aux_sym_6129 z F + aux_sym_2804 z ^ 2 / (2 * ρ)) + t * aux_sym_2804 F * (dist p₂ (z ⊞₂ ρ • F) + dist y₂ (ρ • F)) := by
  have hn : S.aux_sym_10069 (S.aux_sym_344 (t • F)) = 0 := (S.aux_sym_195.dist_nnreal_eq_zero_lem (t • F) (t • F)).2.1
  have htF : (t • F).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hF, mul_zero]
  have h_step_26213 : (ρ • F).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_sym_1080, hF, mul_zero]
  have h_step_10735 : (z ⊞₂ ρ • F).aux_sym_181 = 0 := by rw [aux_sym_4249.aux_sym_6440.aux_eq_lem_2289, hz, h_step_26213, add_zero]
  have hdn : dist (S.aux_sym_344 (t • F)) AuxNs423.o = t * aux_sym_2804 F := by
    have h0 := S.aux_sym_195.dist_eq_lem_21 (t • F)
    rw [aux_sym_9833.aux_eq_lem_12444 htF, aux_eq_lem_14871] at h0
    exact h0
  have e1 : |S.b p₂ (S.aux_sym_344 (t • F)) - S.b (z ⊞₂ ρ • F) (S.aux_sym_344 (t • F))| ≤
      dist p₂ (z ⊞₂ ρ • F) * (t * aux_sym_2804 F) := by
    rw [← hdn]; exact aux_sym_9833.dist_le_lem_61 S.aux_sym_195 hp₂ h_step_10735 hn
  have e2 : |S.b y₂ (S.aux_sym_344 (t • F)) - S.b (ρ • F) (S.aux_sym_344 (t • F))| ≤ dist y₂ (ρ • F) * (t * aux_sym_2804 F) := by
    rw [← hdn]; exact aux_sym_9833.dist_le_lem_61 S.aux_sym_195 hy₂ h_step_26213 hn
  have aux_sym_7858 : S.b (z ⊞₂ ρ • F) (S.aux_sym_344 (t • F)) ≤ aux_sym_2804 (z ⊞₂ ρ • F) * (t * aux_sym_2804 F) := by
    have h0 := S.aux_sym_195.dist_le_lem_175 (z ⊞₂ ρ • F) (S.aux_sym_344 (t • F))
    rw [aux_sym_9833.aux_eq_lem_12444 h_step_10735] at h0
    rw [← hdn]
    exact (le_abs_self _).trans h0
  have aux_sym_755 : (ρ : ℝ) * (t * aux_sym_2804 F ^ 2) ≤ S.b (ρ • F) (S.aux_sym_344 (t • F)) := by
    have h0 := (S.aux_sym_195.dist_eq_zero_lem_4 (ρ • F) (t • F)).1
    rw [aux_sym_9833.aux_eq_lem_12444 h_step_26213, aux_sym_9833.aux_eq_lem_12444 htF, aux_sym_1725, eq_of_nnreal_lem_359, aux_sym_2604] at h0
    exact h0
  have aux_sym_6595 : aux_sym_2804 (z ⊞₂ ρ • F) ^ 2 = aux_sym_2804 z ^ 2 + (ρ : ℝ) ^ 2 * aux_sym_2804 F ^ 2 + 2 * ρ * aux_sym_6129 z F := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359]
    ring
  have h_step_39170 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have aux_sym_8197 : aux_sym_2804 F * aux_sym_2804 (z ⊞₂ ρ • F) ≤ ρ * aux_sym_2804 F ^ 2 + aux_sym_6129 z F + aux_sym_2804 z ^ 2 / (2 * ρ) := by
    have hsq := sq_nonneg ((ρ : ℝ) * aux_sym_2804 F - aux_sym_2804 (z ⊞₂ ρ • F))
    have hr : (ρ : ℝ) * (ρ * aux_sym_2804 F ^ 2 + aux_sym_6129 z F + aux_sym_2804 z ^ 2 / (2 * ρ)) =
        ρ ^ 2 * aux_sym_2804 F ^ 2 + ρ * aux_sym_6129 z F + aux_sym_2804 z ^ 2 / 2 := by
      field_simp
    have key : (ρ : ℝ) * (aux_sym_2804 F * aux_sym_2804 (z ⊞₂ ρ • F)) ≤
        (ρ : ℝ) * (ρ * aux_sym_2804 F ^ 2 + aux_sym_6129 z F + aux_sym_2804 z ^ 2 / (2 * ρ)) := by
      rw [hr]
      nlinarith [hsq, aux_sym_6595]
    exact le_of_mul_le_mul_left key h_step_39170
  have h_step_33036 := mul_le_mul_of_nonneg_left aux_sym_8197 t.2
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, aux_sym_7858, aux_sym_755, h_step_33036]

end aux_sym_10207
