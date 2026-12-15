import Proofs.MatrixLinear.UIdealIdeal
import Proofs.MatrixLinear.XSuppSumMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U
open MatrixLinearNs2372 MvPolynomial

theorem artin_galois_eq_lem_7300 (linear_recurrence_eq_lem_486 : F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : F.CoreArithmeticNs234) (tensorKronecker : F.ArtinGaloisStruct496) (finrankDef_12 : ArtinGaloisStruct8) {g M : ℕ} {V : Set (ArtinGaloisNs1088 g)} (lv : ConvexMeasureSitesNs g M) (hV : Sub M V) :
    ∃ J : Fin (matrixLinearDef_510 M V + 1) → MatrixLinearNs1568 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (matrixLinearDef_510 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have mvpolyPolyDef_182 := finrankDef_12 g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ absDef_314 g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((linear_recurrence_eq_lem_500 _ _ _ _ _ mvpolyPolyDef_182).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have h_step_hyp_23984 : matrixLinearDef_510 M V = _ := (tensorKronecker _ _ _ _ _ mvpolyPolyDef_182).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := linear_recurrence_eq_lem_486 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_step_hyp_23984.le
  have mem : ∀ P, (∀ τ ∈ V, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → aeval (F.linear_recurrence_le_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ τ) P = 0) → P ∈ F.mvpolyPolyIdealDef_66 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear h_step_hyp_23984 a1
  generalize matrixLinearDef_510 M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have MatrixLinearNs1918 := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.artin_galois_le_of_mvpoly_poly_lem_74 hQ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → MatrixLinearNs1568 g M))
    rw [show aeval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.linear_recurrence_le_lem] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.polynomial_rings_ne_zero_lem_522 hQ h0 0
  have e := key (Fin.tail x)
  rw [MatrixLinearNs1918, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem mvpoly_poly_val_le_lem (fx : SchemesCurvesNs450) {g M : ℕ} {V : Set (ArtinGaloisNs1088 g)} (lv : ConvexMeasureSitesNs g M) (hV : Sub M V) :
    ∃ J : Fin (matrixLinearDef_510 M V + 1) → MatrixLinearNs1568 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (matrixLinearDef_510 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ J) Q = 0) → Q = 0 :=
  artin_galois_eq_lem_7300 fx.val_fld_2068 fx.val_fld_1576 fx.val_fld_4112 fx.val_fld_3482 lv hV

end CoreArithmeticNs1418.U
