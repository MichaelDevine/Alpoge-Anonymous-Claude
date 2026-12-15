import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticNs2570
import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

def mvpolyPolyAbsDef {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def CoreArithmeticNs1978 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (mvpolyPolyAbsDef n u).Monic ∧
  (mvpolyPolyAbsDef n u).natDegree = n + 1 ∧ (mvpolyPolyAbsDef n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ mvpolyPolyAbsDef n (algebraMap F E u) = ∏ i, (X - C (α i)))

def WittSubspaceNs1184 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → mvpolyPolyAbsDef n u = ∏ i, (X - C (α i)) → w K ≤ core_arithmetic_eq_lem_70 w.1 α

def WittSubspaceNs602 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → mvpolyPolyAbsDef n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ diffHeight α

def WittSubspaceNs990 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ ArtinGaloisNs3078 (mvpolyPolyAbsDef n u) w}.Finite ∧ primeSum {w | ¬ ArtinGaloisNs3078 (mvpolyPolyAbsDef n u) w} ≤ finrank ℚ F * Real.log m

def ArtinGaloisNs1046 : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def matrix_linear_mem_lem_8 (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def CoreArithmeticNs2246 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  matrix_linear_mem_lem_8 e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def CombinatoricsGraphNs498 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  matrix_linear_mem_lem_8 e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def CoreArithmeticNs2948 : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * matrix_linear_mem_lem_8 e t

def CoreArithmeticNs1396 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def IsWittSubspaceEqPred1376 : Prop := DiscrNatDegProdStruct → CoreArithmeticNs1978

def IsWittSubspaceEqPred318 : Prop := DiscrNatDegProdStruct → CoreArithmeticNs1978 → WittSubspaceNs1184

def IsWittSubspaceEqPred76 : Prop := WittSubspaceNs1184 → WittSubspaceNs602

def IsWittSubspaceEqPred1054 : Prop := FinPlaceInjStruct4 → CoreArithmeticNs1978 → WittSubspaceNs990

def IsWittSubspaceEqPred1204 : Prop := CoreArithmeticNs1978 → WittSubspaceNs602 → WittSubspaceNs990 → CoreArithmeticNs2570

def IsWittSubspaceEqPred590 : Prop := CoreArithmeticNs1978 → WittSubspaceNs602 → WittSubspaceNs990 → ArtinGaloisNs1046 → CoreArithmeticNs1402

def IsWittSubspaceEqPred1236 : Prop := DiscrNatDegProdStruct → CoreArithmeticNs2246 → CombinatoricsGraphNs498 → CoreArithmeticNs2948 → CoreArithmeticNs1396

def IsWittSubspaceEqPred978 : Prop := CoreArithmeticNs1396 → IsDiscrNatDegNormExistsPred

def IsWittSubspaceEqPred1124 : Prop := DiscrNatDegProdStruct → CoreArithmeticNs1396 → CoreArithmeticNs3542

structure WittSubspaceNs1034 : Prop where
  val_fld_5228 : ArtinGaloisNs1046
  val_fld_700 : CoreArithmeticNs2246
  val_fld_5838 : CombinatoricsGraphNs498
  val_fld_3592 : CoreArithmeticNs2948
  val_fld_1876 : IsWittSubspaceEqPred1376
  val_fld_6086 : IsWittSubspaceEqPred318
  val_fld_1312 : IsWittSubspaceEqPred76
  val_fld_5388 : IsWittSubspaceEqPred1054
  val_fld_810 : IsWittSubspaceEqPred1204
  val_fld_2808 : IsWittSubspaceEqPred590
  val_fld_6516 : IsWittSubspaceEqPred1236
  val_fld_66 : IsWittSubspaceEqPred978
  val_fld_3924 : IsWittSubspaceEqPred1124

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (h₁ : DiscrNatDegProdStruct) (h₂ : FinPlaceInjStruct4) :
    CoreArithmeticNs2570 ∧ CoreArithmeticNs1402 ∧ IsDiscrNatDegNormExistsPred ∧ CoreArithmeticNs3542 := by
  have val_fld_1876 := s.val_fld_1876 h₁
  have val_fld_6086 := s.val_fld_6086 h₁ val_fld_1876
  have val_fld_1312 := s.val_fld_1312 val_fld_6086
  have val_fld_5388 := s.val_fld_5388 h₂ val_fld_1876
  have val_fld_810 := s.val_fld_810 val_fld_1876 val_fld_1312 val_fld_5388
  have val_fld_2808 := s.val_fld_2808 val_fld_1876 val_fld_1312 val_fld_5388 s.val_fld_5228
  have val_fld_6516 := s.val_fld_6516 h₁ s.val_fld_700 s.val_fld_5838 s.val_fld_3592
  have val_fld_66 := s.val_fld_66 val_fld_6516
  have val_fld_3924 := s.val_fld_3924 h₁ val_fld_6516
  exact ⟨val_fld_810, val_fld_2808, val_fld_66, val_fld_3924⟩

end Arithmetic2.MilnorWood.MatrixLinearNs1664
