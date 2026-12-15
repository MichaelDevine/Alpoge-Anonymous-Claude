import Proofs.PolynomialRings.PolynomialRingsNs1080PolyAbsLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1510Add

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1510
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem matrix_linear_prop_of_matrix_lem (mvpoly_poly_eq_lem_1152 : ∃ ρ, 1 < v ρ) (h_exists_hyp_94 : ∃ ρ, 1 < v' ρ) : PolynomialRingsNs1080.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := abelian_heights_le_lem_14 d
  have c := propIndicator (S := S) (P := fun k x => x ∈ PolynomialRingsNs1080.core_arithmetic_eq_lem_154 (k + 1) (S : Set (K × K'))) (fun _ => PolynomialRingsNs1080.ArtinGaloisStruct12) ⟨PolynomialRingsNs1080.coeff_eq_lem_2, PolynomialRingsNs1080.coreArithmeticDef_42, PolynomialRingsNs1080.mvpoly_poly_eq_lem_14 PolynomialRingsNs1080.coreArithmeticDef_42⟩
    fun _ _ _ p q => ⟨PolynomialRingsNs1080.add p q, PolynomialRingsNs1080.mul p q⟩
  obtain ⟨b', g⟩ := matrixMatrixDef_114 mvpoly_poly_eq_lem_1152 h_exists_hyp_94 (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (PolynomialRingsNs1080.up (c _ x p) l') y (PolynomialRingsNs1080.up (c _ y q) l')) b
  have e : ∀ f ∈ PolynomialRingsNs1080.CombinatoricsGraphNs8 d (PolynomialRingsNs1080.core_arithmetic_eq_lem_154 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (core_arithmetic_prop_lem_8 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (ArtinGaloisStruct12 (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ mvpoly_poly_eq_lem_20, e ▸ mvpoly_poly_eq_lem, ArtinGaloisStruct12 (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem matrix_linear_iff_lem_120 : PolynomialRingsNs1080.PolynomialRingsNs756 (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem mvpoly_poly_eq_lem_1152 {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem val_ne_lem_12 : PureShimuraBounds.K.IsPolynomialRingsEqPred970 := PolynomialRingsNs1080.artin_galois_le_lem_1664 (T := IsMvpolyPolyValNePred) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => matrix_linear_iff_lem_120 (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => matrix_linear_prop_of_matrix_lem (mvpoly_poly_eq_lem_1152 w.2) (mvpoly_poly_eq_lem_1152 w'.2)

end PureShimuraBounds.MatrixLinearNs1510
