import Proofs.CoreArithmetic.YPrimePred36
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries IsLocalRing
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 matrix_linear_le_lem_816 det_eq_lem sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 hiding polynomial_rings_eq_lem_7404
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
abbrev IsPrimePropPred {h_step_hyp_11836 Sₜ} {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (_ : CoreArithmeticNs3250 h_step_hyp_11836 Sₜ Q) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
  [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) : Prop := Q e 0
abbrev IsPrimeEqPred44 {h_step_hyp_11836 Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop} (_ : CoreArithmeticNs2020 h_step_hyp_11836 Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p N N' m : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {P Q : ArtinGaloisNs1088 e} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {h h' h₃ b : CoreArithmeticNs1920 e.s.N e.K}
  {r : PolynomialRingsNs1660 e.toLoc} {G G' Γ k k' : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 m e.W)} {G₀ γ : CoreArithmeticNs1920 e.s.N e.W} {ε : MatrixLinearNs1250 m e.W →+* e.w.V} {φ : MatrixLinearNs1250 m e.W →+* MatrixLinearNs1250 m e.W}
variable (E : SchemesCurvesNs264 e) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12)
include E
theorem core_arithmetic_eq_lem_14138 {matrixDef_160 : IsCoreArithmeticEqZeroPred48} (nb : IsPrimeEqPred44 matrixDef_160 e.toLoc) (Δ : ArtinGaloisNs88 Λ P) (φ i) : IsSumEqPred30 e.H Δ.a (e.complex_analytic_eq_lem_4 Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.combinatoricsGraphDef_256
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.artinGaloisDef_1360 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (witt_subspace_eq_lem_834 e u.1 f) (core_arithmetic_eq_lem_13250 E Δ)
    ⟨1, (E.K Λ).mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) Δ.a.φ, (one_mul _).symm⟩ linear_recurrence_eq_lem_228 (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (artin_galois_eq_zero_lem_220 (ideal_mem_lem_64 E) (E.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include mvpolyPolyIdealDef_138
theorem ideal_exists_lem_4 {matrix_linear_eq_lem_308 : IsIdealExistsPred24} (core_arithmetic_eq_lem_9548 : IsPrimeEqPred44 matrix_linear_eq_lem_308 e.toLoc) (Δ : ArtinGaloisNs88 Λ P) (abelianHeightsDef_260 : e.CoreArithmeticNs2910 Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.CoreArithmeticNs2776 h₃ Δ.h)
    {G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} (wn : coreArithmeticDef_382 p e.H e.μ Λ G) (w : e.CoreArithmeticNs2910 Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, ConvexMeasureNs1988 p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ SchemesCurvesNs588 e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ CoreArithmeticNs1482 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * mvpolyPolyDef_574 e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, witt_subspace_eq_lem_2272⟩ := sl
  obtain ⟨j, mvpolyPolyDef_950, rfl⟩ := E.convexMeasureDef_860.1 s2
  have o := Δ.ok.1
  have core_arithmetic_eq_lem_9840 : mvpolyPolyDef_574 e j ∈ MatrixLinearNs1452.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (mvpolyPolyDef_574 e j) (det_eq_lem_344 w.1), ← witt_subspace_eq_lem_2272]; exact mul_mem (matrix_eq_lem_292 e.hH.1 w.1).1 abelianHeightsDef_260.1
  have cm : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := matrix_mem_lem_186 ((E.matrix_linear_eq_of_ideal_lem (matrix_linear_eq_lem_2878 w.1) w.2.2).1.mul_left_cancel (by
    have := abelianHeightsDef_260.2.2
    rw [witt_subspace_eq_lem_2272, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : CoreArithmeticNs2796 p e.H Δ.a e.artinGaloisDef_1360 constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 (core_arithmetic_eq_lem_13250 E Δ)]; exact (E.K Λ).mvpoly_poly_eq_lem o E.matrix_eq_lem_36 _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := core_arithmetic_eq_lem_9548 Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.tensorPower.1 (wittPrimeDef_28 E mvpolyPolyIdealDef_138) fb wn
    ⟨(E.polynomial_rings_eq_lem_90 (.id _) mvpolyPolyDef_950).1.1, fun a b c => core_arithmetic_eq_lem_23054 core_arithmetic_eq_lem_9840 a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_val_hyp_172, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.matrix_eq_lem_36 y.1).2 Y y
  obtain ⟨_, core_arithmetic_eq_lem_7884, core_arithmetic_eq_lem_4108⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, artin_galois_eq_lem_2994 E mvpolyPolyIdealDef_138 a1 ?_, mvpolyPolyDef_950, witt_subspace_eq_lem_2272⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_eq_of_matrix_lem_126 y2), map_mul]
  exact mul_mem core_arithmetic_eq_lem_9840 ((E.polynomial_rings_eq_lem_90 (.id _) (core_arithmetic_eq_lem_7884.aut core_arithmetic_eq_lem_4108 (core_arithmetic_eq_lem_7884.sum_ne_zero_of_abs_lem core_arithmetic_eq_lem_4108 y2 (E.IsMatrixLinearLePred76 ▸ h_val_hyp_172))).2).2.2 _)
theorem ideal_exists_lem_66 {matrixDef_160 : IsCoreArithmeticEqZeroPred48} (nb : IsPrimeEqPred44 matrixDef_160 e.toLoc) {matrix_linear_eq_lem_308 : IsIdealExistsPred24} (core_arithmetic_eq_lem_9548 : IsPrimeEqPred44 matrix_linear_eq_lem_308 e.toLoc) (IsMatrixSumEqPred2 : ∀ P Q : ArtinGaloisNs1088 e, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P) (Δ : ArtinGaloisNs88 Λ P)
    (m : MatrixLinearNs2044 P h b) (sl : e.CoreArithmeticNs2776 h h₃) {G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} (wn : coreArithmeticDef_382 p e.H e.μ Λ G) (w : e.CoreArithmeticNs2910 Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : MatrixLinearNs1250 Δ.m e.W →+* MatrixLinearNs1250 1 e.W) (κ : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) (P' : ArtinGaloisNs1088 e), IsArtinGaloisNeZeroPred6 e.H Λ κ ∧ CoreArithmeticNs3732 e.H e.μ κ ∧ CoreArithmeticNs1482 0 Λ κ ∧
      TensorLiouvilleNs16 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ ArtinGaloisNs2082 P P' ∧ P'.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ MatrixLinearNs718 P' h₃ b ∧
      IsIdealPrimeValExistsPred2 Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨linear_recurrence_eq_lem_486, s1, abelianHeightsDef_260⟩ := combinatoricsGraphDef_256 E mvpolyPolyIdealDef_138 IsMatrixSumEqPred2 Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_step_hyp_34286, mvpolyPolyDef_950, witt_subspace_eq_lem_2272⟩ := ideal_exists_lem_4 (r := r) E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 Δ abelianHeightsDef_260 (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1120 sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.combinatoricsGraphDef_256
  have o := Δ.ok.1
  have K := E.K Λ
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := mvpolyPolyIdealDef_138 p 1 _ _ combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E)
  have q := mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  have lin_indep_exists_lem := core_arithmetic_prop_lem_1152 K o (E.K ⊤) (witt_subspace_eq_lem_834 e u.1 f) abelian_heights_le_lem_112 (core_arithmetic_eq_lem_14138 E nb Δ φ) f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 le_top z.2.2.1 (z.2.1 _ r.tensorPower.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, witt_subspace_eq_lem_2896 (pull K o (E.K ⊤) (witt_subspace_eq_lem_834 e u.1 f) abelian_heights_le_lem_112 (core_arithmetic_eq_lem_14138 E nb Δ φ) E.matrix_eq_lem_36 y.1 y) (complex_analytic_eq_lem_4 Δ.c).φ (complex_analytic_eq_lem_4 Δ.c).G⟩
  have core_arithmetic_le_lem_1694 := E.sum_ne_zero_of_abs_lem u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 _)))
  obtain ⟨P', r', v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 t.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e (h₃ * mvpolyPolyDef_574 e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : ArtinGaloisNs2082 P P' := E.trans n (core_arithmetic_eq_lem_1368 r' (by
    rw [show IsNormLePred22 e (Y'.map e.ι) = coreArithmeticDef_926 e (mvpolyPolyDef_574 e Y') from rfl, ← map_mul (coreArithmeticDef_926 e), Matrix.mul_assoc, ← map_mul (mvpolyPolyDef_574 e), e1, map_mul (mvpolyPolyDef_574 e) (_ * _),
      ← Matrix.mul_assoc, ← witt_subspace_eq_lem_2272, map_mul (coreArithmeticDef_926 e)]
    exact u) v t)
  obtain ⟨y', a', E', s, matrixLinearDef_800, on⟩ := schemes_curves_exists_lem_172 v
  have linear_recurrence_eq_lem_500 : (κ * Δ.k.map ξ).map constantCoeff ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (det_eq_of_matrix_lem_126 (E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).1), e1]
    exact mul_mem (mul_mem mvpolyPolyDef_950 linear_recurrence_eq_lem_486) (E.polynomial_rings_eq_lem_90 (.id _) core_arithmetic_le_lem_1694).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_step_hyp_34286, y.1, core_arithmetic_eq_lem_818 n' s, matrixLinearDef_800, ?_, ⟨φ, f, lin_indep_exists_lem⟩, E', on, rfl⟩
  obtain ⟨-, polynomial_rings_eq_lem_4406, F', polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := lin_indep_exists_lem
  exact ⟨_, E.convexMeasureDef_860.2 ⟨_, linear_recurrence_eq_lem_500, rfl⟩, IsCoreArithmeticEqPred1214 (IsCoreArithmeticEqPred1214 polynomial_rings_eq_lem_4406 _) _, mul_mem (matrix_linear_eq_lem_2878 w.1) ((E.polynomial_rings_eq_lem_90 (.id _) linear_recurrence_eq_lem_500).2.2 _), Δ.c, _, matrix_linear_iff_lem_538 v s, φ, _, f,
    core_arithmetic_eq_lem_13326 polynomial_rings_eq_lem_3516 _ q, polynomial_rings_prop_of_matrix_det_lem_6 w.2.2 (wittSubspaceDef_846 polynomial_rings_exists_lem_690 _ q)⟩
end PureShimura.CoreArithmeticNs1734.Y
