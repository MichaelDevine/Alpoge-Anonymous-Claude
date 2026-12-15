module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.PolynomialRings.CorollariesPolyCoeffEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev ZmodStruct26 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem zmod_ne_zero_lem_92 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance ZmodStruct26.val_fld_820 (p : ℕ) :
    MulAction SL(2, ℤ) (ZmodStruct26 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, zmod_ne_zero_lem_92 g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem artin_galois_prop_of_coeff_lem_8 {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem prime_zmod_mem_lem_6 : IsAlgebraic ℚ (zmodDef_408 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem core_arithmetic_mem_lem_1318 {x : ℂ} (hx : x ∈ matrixZmodPrimeDef p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : matrixZmodPrimeDef p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (prime_zmod_mem_lem_6 (p := p))
  exact hle hx

theorem core_arithmetic_prop_of_zmod_lem_84 (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (discrMatrixDef τ)) : IsAlgebraic ℚ (absZmodDef_24 k p v τ) := by
  classical
  by_cases core_arithmetic_eq_lem_15176 : v = 0
  · rw [core_arithmetic_eq_lem_15176, matrix_zmod_eq_zero_lem_14]
    exact isAlgebraic_zero
  let f : ZmodStruct26 p → ℍ → ℂ := fun w σ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p w.1 σ
  have matrix_linear_eq_lem_5150 : ∀ w : ZmodStruct26 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      CoreArithmeticNs3652 p p (f w) β := fun w => core_arithmetic_prop_lem_1950.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (abelianHeightsDef_274 k p : ℂ) *
      absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [core_arithmetic_prop_lem_1950.2.1 k p g w.1 σ]
  obtain ⟨P, h_step_hyp_1450, hPc, hPe⟩ := poly_coeff_eq_zero_of_prime_lem core_arithmetic_eq_lem_4080 f p matrix_linear_eq_lem_5150 hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => core_arithmetic_mem_lem_1318 hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, core_arithmetic_eq_lem_15176⟩
  have hm : (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (artin_galois_prop_of_coeff_lem_8 h_step_hyp_1450 hPc hPe)
  have coeff_ne_zero_of_val_lem : (abelianHeightsDef_274 k p : ℂ) ≠ 0 := by
    simp [abelianHeightsDef_274, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ coeff_ne_zero_of_val_lem (absZmodDef_24 k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end Corollaries.ConvexMeasureNs62
