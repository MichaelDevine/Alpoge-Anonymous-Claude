module
public import Proofs.ArtinGalois.CoreArithmeticNs3310NcardAbsExists
public import Proofs.CoreArithmetic.PolynomialRingsNs518CoreArithmeticEq
public import Proofs.ArtinGalois.PolynomialRingsNs518CardLeFinrank
public import Proofs.CombinatoricsGraph.PolynomialRingsNs518CardEqZero
public import Proofs.CoreArithmetic.PolynomialRingsNs518CoreArithmeticEqPart2
public import Proofs.ArtinGalois.PolynomialRingsNs518ArtinGaloisEq
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankLinIndep
public import Proofs.WittSubspace.PolynomialRingsNs518SumMem2146
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightFinrank
public import Proofs.WittSubspace.HeightsInfPlaceSum
public import Proofs.WittSubspace.HeightsFinPlaceEq
public import Proofs.WittSubspace.HeightsWittSubspaceLt
public import Proofs.AbelianHeights.HeightsLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
open NumberField Module IntermediateField AbcStatement Height

namespace ArtinGaloisNs2138

theorem inf_place_fin_place_log_height_le_lem {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem mvpolyPolyDef_34 : Arithmetic2.PolynomialRingsNs518.CombinatoricsGraphNs18 :=
  Arithmetic2.PolynomialRingsNs518.artin_galois_eq_lem_7882 Arithmetic2.PolynomialRingsNs518.finrank_eq_lem_316
    (Arithmetic2.PolynomialRingsNs518.artin_galois_eq_lem_8412 Arithmetic2.PolynomialRingsNs518.abs_eq_lem_106
      Arithmetic2.PolynomialRingsNs518.core_arithmetic_eq_lem_13090)
    Arithmetic2.PolynomialRingsNs518.artin_galois_eq_lem_8028 Arithmetic2.PolynomialRingsNs518.witt_subspace_eq_lem_518

theorem finrank_sum_le_of_prime_spectrum_ideal_lem_2 (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using mvpolyPolyDef_34
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [inf_place_fin_place_log_height_le_lem]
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

theorem ncard_abs_le_of_finrank_lem (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => Arithmetic2.PolynomialRingsNs518.core_arithmetic_eq_lem_9868 e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_closed_hyp_32 : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, inf_place_fin_place_log_height_le_lem]
    constructor <;> intro h <;> nlinarith
  rw [h_closed_hyp_32]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem linear_recurrence_eq_lem_410 (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.AbelianHeightsNs108.log_height_finrank_eq_lem_76
    (Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.witt_subspace_ne_zero_lem_244 Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.inf_place_eq_lem_20
      Arithmetic2.AbelianHeightsRootsNs.Frame.Heights.fin_place_eq_lem_46) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end ArtinGaloisNs2138

theorem core_arithmetic_eq_lem_12248 : ArtinGaloisNs2138 :=
  ⟨ArtinGaloisNs2138.finrank_sum_le_of_prime_spectrum_ideal_lem_2, ArtinGaloisNs2138.ncard_abs_le_of_finrank_lem, ArtinGaloisNs2138.linear_recurrence_eq_lem_410⟩

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
