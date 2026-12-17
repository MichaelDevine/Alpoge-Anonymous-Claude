module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly74
public import Proofs.NumberField.NumberFieldMod29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe14
public import Proofs.Finset.FinsetCardIUnionEqZero
public import Proofs.Complex.ComplexMod7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly60
public import Proofs.NumberField.NumberFieldPlaceMatrixEq10
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe13
public import Proofs.NumberField.NumberFieldPlaceFinrankEq13
public import Proofs.NumberField.NumberFieldPlace
public import Proofs.NumberField.NumberFieldPlaceAlgHomLt
public import Proofs.NumberField.NumberFieldPolyFinrankEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_8946
open NumberField Module IntermediateField aux_sym_4157 Height

namespace AuxNs4628

theorem aux_sym_8527 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem aux_decl_251 : aux_sym_5167.AuxNs1607.AuxNs287 :=
  aux_sym_5167.AuxNs1607.aux_lem_25120 aux_sym_5167.AuxNs1607.aux_lem_30614
    (aux_sym_5167.AuxNs1607.aux_lem_26614 aux_sym_5167.AuxNs1607.aux_lem_2046
      aux_sym_5167.AuxNs1607.aux_lem_16934)
    aux_sym_5167.AuxNs1607.aux_lem_25590 aux_sym_5167.AuxNs1607.aux_lem_5150

theorem aux_le_lem_9312 (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using aux_decl_251
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [aux_sym_8527]
    have := hx t htT
    nlinarith) hT
  have hle : |C (finrank ℚ F)| * (finrank ℚ F : ℝ) ≤ ∑ e ∈ Finset.range (d + 1), |C e| * e :=
    Finset.single_le_sum (f := fun e : ℕ => |C e| * (e : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  calc Real.log |(discr F : ℝ)| ≤ C (finrank ℚ F) * (finrank ℚ F * (1 + H)) := hbound
    _ ≤ |C (finrank ℚ F)| * finrank ℚ F * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)

theorem aux_le_lem_121 (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => aux_sym_5167.AuxNs1607.aux_sym_4360 e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_10179 : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, aux_sym_8527]
    constructor <;> intro h <;> nlinarith
  rw [h_step_10179]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem aux_eq_lem_6672 (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := aux_sym_5167.AuxNs4620.Frame.AuxNs1028.AuxNs1385.finrank_alg_hom_eq_lem_22
    (aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_26295 aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_24353
      aux_sym_5167.AuxNs4620.Frame.AuxNs1028.aux_lem_31663) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end AuxNs4628

theorem aux_sym_5400 : AuxNs4628 :=
  ⟨AuxNs4628.aux_le_lem_9312, AuxNs4628.aux_le_lem_121, AuxNs4628.aux_eq_lem_6672⟩

end aux_sym_5167.aux_sym_9420.aux_sym_8946
