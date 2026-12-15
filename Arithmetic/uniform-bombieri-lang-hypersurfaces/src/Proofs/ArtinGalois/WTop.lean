import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.ArtinGaloisNs238ArtinGalois102
import Proofs.ArtinGalois.ArtinGaloisNs238SubmoduleMvpolyPoly
import Proofs.CoreArithmetic.WAbsSumEq
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs2046.W
open IntermediateField GT Set UniformBounds UniformBounds.MatrixLinearNs1860
open DynamicalSetting (ArtinGaloisStruct462)

theorem top (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sub : UniformBounds.IsMatrixLinearEqPred912) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (artin_galois_prop_of_mvpoly_poly_lem_186 : UniformBounds.IsPolynomialRingsNeZeroPred12) : UniformPoints2.W.IsMatrixLinearEqPred862 := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, ArtinGaloisNs2070⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → UniformPoints2.MatrixLinearNs2814 d m → UniformPoints2.MatrixLinearNs2814 d (j * m) := fun d m j ideal_zmod_eventually_lem h k K _ _ _ _ _ fg polynomial_rings_eq_lem_2166 t gt => by
    have l := h k K fg polynomial_rings_eq_lem_2166 t gt
    obtain ⟨σ, _, _, z, D, polynomial_rings_iff_lem_218, -⟩ := id l
    exact ((matrix_linear_eq_lem_10882 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 m).2.2.2.2.1 l).1 j ideal_zmod_eventually_lem
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, UniformPoints2.MatrixLinearNs2814 d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨linear_recurrence_eq_lem_96, h⟩ := hf n _ ih.1 ih.2
      rw [ArtinGaloisNs2070]
      refine ⟨Nat.mul_pos linear_recurrence_eq_lem_96 ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ linear_recurrence_eq_lem_96 (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D polynomial_rings_eq_lem_2166 gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : ConvexMeasureSitesNs k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra ArtinGaloisStruct462 F) := by
      have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := submoduleDef_248 k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K gt.1 F
    exact UniformPoints2.ArtinGaloisNs2656.artin_galois_eq_lem_9824 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 j gt.1 polynomial_rings_eq_lem_2166 fr (UniformPoints2.ArtinGaloisNs238.artin_galois_prop_lem_102 matrixLinearDef_1116 deriv_norm_integral_le_lem_2 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 ((hM (n + 1)).2 n n.lt_succ_self) (sum_iff_lem_44.1 k F L K j gt.1 polynomial_rings_eq_lem_2166 fr).1
      (fr.2.trans t) (sub k F L K j gt (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 gt.1) (ArtinGaloisNs1562.matrix_linear_eq_lem_10552 _ fr.1)))
  have g := UniformPoints2.ArtinGaloisNs2656.matrix_linear_exists_lem_284 matrixLinearDef_1116 sum_iff_lem_44 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 artin_galois_prop_of_mvpoly_poly_lem_186 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ polynomial_rings_eq_lem_2166
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (IsMvpolyPolyCardExistsPred10 fb M0 ArtinGaloisNs2070 n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, UniformPoints2.ArtinGaloisNs2656.matrixDef_8 (UniformBounds.submodule_iff_lem_30.1 p), UniformPoints2.ArtinGaloisNs2656.matrixDef_8 (UniformBounds.submodule_iff_lem_30.1 q), rfl⟩
end UniformPoints2.CoreArithmeticNs2046.W
