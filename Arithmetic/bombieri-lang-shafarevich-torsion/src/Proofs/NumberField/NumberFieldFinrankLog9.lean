import Proofs.WittVector.WittNumberFieldPlaceDefs3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht finrankIdealLogDef_6)

def numberFieldFinrankLogDef_109 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (finrankIdealLogDef_6 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      numberFieldFinrankLogDef_10 B k

def auxDef_8155 : Prop := ∀ r n : ℕ,
  numberFieldFinrankLogDef_109 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def auxDef_5640 : Prop := numberFieldDef_42 → auxDef_8382 → numberFieldDef_146 → (∀ d, numberFieldSumDef_4 d (aux_sym_217 d
  3)) →
  numberFieldMvpolyFinrankDef_15 → AuxNs1516 → auxDef_8155

theorem aux_lem_16025 (h : auxDef_8155) : SharpInequalityFixedDegreeInternal := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [numberFieldFinrankLogDef_10, numberFieldFinrankLogDef_102, discr_rat] using this

end aux_sym_5167.AuxNs1036
