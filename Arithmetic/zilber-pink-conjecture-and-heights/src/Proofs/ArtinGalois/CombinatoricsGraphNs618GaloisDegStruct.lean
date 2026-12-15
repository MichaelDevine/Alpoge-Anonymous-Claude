module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618WittSubspaceNs958
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisExistsPart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

structure GaloisDegStruct : Prop where
  arith : ∃ A : MatrixLinearNs110, IsPrimeMemPred4 A ∧ IsMatrixPrimeEqPred4 A
  degree : ∀ A : MatrixLinearNs110, Nonempty (ConvexMeasureNs62 A)
  witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000
  matrix_linear_mem_lem_64 : IsConvexMeasureIffPred8
  baseChange : GaloisFinrankStruct4

def IsGaloisGaloisExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : CombinatoricsGraphNs232 L, c₀ ≤ w.artinGaloisDef_1328

theorem artin_galois_eq_of_galois_lem_36 (h : GaloisDegStruct) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : IsGaloisGaloisExistsPred L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := artin_galois_eq_of_galois_lem_10 L A d (h.witt_subspace_eq_of_mvpoly_poly_lem_350 A d) hA hF h.baseChange
  obtain ⟨artinGaloisDef_1328, m0, hle, h_eq_hyp_9320⟩ := H.artin_galois_exists_lem_768 c₀
  have hK : ∀ P : Nat.Primes, ∃ α : PrimeZmodPrimeStruct P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (convex_measure_eq_lem_3720 (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, ConvexMeasureNs90 (p := (P : ℕ)) (core P).W' := fun P =>
    (convex_measure_eq_lem_3700 (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toConvexMeasureReductionNs := H
      artinGaloisDef_1328 := artinGaloisDef_1328
      m0 := m0
      val_fld_6436 := h_eq_hyp_9320
      matrix_linear_mem_lem_64 := h.matrix_linear_mem_lem_64
      core := core
      digits := digits
      sys := fun P hP => (PlacedTensorLiouville.MatrixLinearNs1650.core_arithmetic_eq_lem_5154 (digits P) hP).some
      IsMultiplicativeSpectrumPoint := ∅
      prop_fld_1344 := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      prime_zmod_mem_fld := fun P hP => absurd hP (hE P)
      prime_mem_fld := fun P hP => absurd hP (hE P)
      prime_mem_fld_2 := fun P hP => absurd hP (hE P) }, hle⟩

end AnalyticZeroFree.Field.Quantitative
