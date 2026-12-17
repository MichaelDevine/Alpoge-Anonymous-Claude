import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.Sheaf.SheafNumberFieldFinrank
import Proofs.NumberField.NumberFieldMvpolyLog6

noncomputable section
namespace aux_sym_5167.AuxNs2703
open NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4368 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs4951

theorem aux_lem_11626 (hL : AuxNs1230) (h_step_31185 : AuxNs416.auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : AuxNs416.numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) (h_step_17875 : AuxNs3527) (h_step_739 : AuxNs4368.numberFieldNormLogDef_2) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (h_step_21497 : numberFieldNormDef G₀)
    (hE : AuxNs4761 (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    sheafNumberFieldFinrankDef_3 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := AuxNs3943.aux_sym_385 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 h_step_21497
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, aux_sym_5944, h_step_2853⟩ := hg {B}
  refine ⟨B, Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837 => ?_⟩
  obtain ⟨C, hC⟩ := h_step_2853 h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h_step_14704 := div_nonneg (log_le_lem_384 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have aux_sym_10051 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu h_step_14704))
  rw [he, add_mul]
  linarith

end AuxNs4951

theorem aux_lem_5367 : AuxNs4951 :=
  fun hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 _ h_step_21497 h =>
    AuxNs4951.aux_lem_11626 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 (E := auxDef_4884) h_step_21497 h

end aux_sym_5167.AuxNs2703
