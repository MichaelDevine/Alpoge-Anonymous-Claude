module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

private theorem core_arithmetic_mem_lem_1324 : CoreArithmeticNs3170 fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem core_arithmetic_mem_lem_856 {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, CombinatoricsGraphNs782 (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ ArtinGaloisNs702 F H x y := by
  choose P Q hP hQ coeff_ne_zero_of_val_lem hw using h
  obtain ⟨p, hp, -⟩ := CoreArithmeticPointNs2.core_arithmetic_mem_lem_204 core_arithmetic_mem_lem_1324 (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := CoreArithmeticPointNs2.core_arithmetic_mem_lem_204 core_arithmetic_mem_lem_1324 (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [core_arithmetic_eq_lem_15256, core_arithmetic_eq_lem_15256, hp o, hq o]
  exact ⟨coeff_ne_zero_of_val_lem o, hw o⟩

theorem core_arithmetic_prop_lem_2210 {g d c k n : ℕ} {Ω : Type} {X : Ω → SchemesCurvesNs262 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (abelianHeightsDef_646 g d) → (X o).K} {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).MatrixLinearNs2534 (J o) (e o) la k n (t o)) :
    MatrixLinearNs230 X J e la k t :=
  ⟨fun o => (h o).mem, core_arithmetic_mem_lem_856 fun o => (h o).small⟩

end Arithmetic2.CurveReduction
