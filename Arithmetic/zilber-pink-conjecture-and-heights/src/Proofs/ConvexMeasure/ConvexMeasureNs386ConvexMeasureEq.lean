import Proofs.ComplexAnalytic.ConvexMeasureNs386LinearRecurrenceLe
import Proofs.MatrixLinear.ArtinGaloisNs2422MatrixLinearEventually
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.MatrixLinearNs812NormExists136
import Proofs.MatrixLinear.MatrixLinearNs1270CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix Complex PureShimura PureShimura.ArtinGaloisNs2422 Filter Topology
section
variable {D : PolynomialRingsNs280} {y₀ y : IsPolynomialRingsEqPred490 D.n ℝ} (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)
theorem convex_measure_eq_zero_lem_508 : D.pm y *ᵥ mvpoly_poly_eq_lem_10 y = 0 := (matrix_linear_eq_zero_lem_1424 y).pm (by simp)
theorem complex_analytic_eq_zero_lem_66 : D.co y y = 0 := by rw [PolynomialRingsNs280.co, convex_measure_eq_zero_lem_508, mulVec_zero, smul_zero]
theorem convex_eq_lem_14 (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (artin_galois_iff_lem_332 h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mvpoly_poly_eq_lem_10, mulVec_add, mulVec_smul] <;> ring
include ch
theorem convex_measure_eventually_lem_128 (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include artinGaloisDef_260
theorem convex_measure_mem_lem_216 (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((artinGaloisDef_260 D).2.2 y h).2.2.2 _ u (artin_galois_eq_lem_7100 ch artinGaloisDef_260 h b).2.1 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 h b).2.2).1 _ (e ▸ (artin_galois_eq_lem_7100 ch artinGaloisDef_260 h a).2.2)
theorem convex_measure_eq_lem_2788 (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → IsPolynomialRingsEqPred490 D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : ComplexAnalyticNs166 (linear_recurrence_le_lem S c) fun z => D.co y₀ (p z)) : ComplexAnalyticNs166 (linear_recurrence_le_lem S c) fun z => D.co y (p z) := by
  have r1 : ComplexAnalyticNs166 (linear_recurrence_le_lem S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixDef_478 D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : ComplexAnalyticNs166 (linear_recurrence_le_lem S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [PolynomialRingsNs280.e2, sq]
    exact ((ComplexAnalyticNs166.const 1).add r1).add ((r1.matrix_linear_eq_lem_10708 r1 (LinearMap.mul ℂ _)).matrix_linear_prop_of_mvpoly_poly_lem_16 ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.matrix_linear_prop_of_mvpoly_poly_lem_16 (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.matrix_linear_eq_lem_10708 (.const (mvpoly_poly_eq_lem_10 y)) toLin'.toLinearMap).matrix_linear_prop_of_mvpoly_poly_lem_16 (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨abelianHeightsDef_260, a1, t1⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 h₀ a
  obtain ⟨complexAnalyticDef_38, -, t2⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 h a
  obtain ⟨f1, f2⟩ := matrix_linear_eventually_of_ideal_prime_lem h₀ abelianHeightsDef_260 a1 t1
  have i0 := (L.complex_analytic_iff_lem_64 h₀).1
  have i := (L.complex_analytic_iff_lem_64 h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ mvpoly_poly_eq_lem_10 y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ matrix_linear_eq_lem_9022 a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ matrix_linear_eq_lem_9022 a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (mvpoly_poly_eq_lem_10 y₀), (core_arithmetic_eq_zero_lem_140 h₀ abelianHeightsDef_260).1, one_mulVec, mulVec_sub, convex_measure_eq_zero_lem_508, sub_zero] at e1
    rw [matrix_linear_eq_lem_8168 complexAnalyticDef_38, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (convex_measure_eventually_lem_128 ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 matrixDef_106 IsPolynomialRingsExistsPred102 artinGaloisDef_132 toC)
open MatrixLinearNs806.MatrixLinearNs812
variable {g : ℕ} {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs1644 D b π) {τ τ' Y : ArtinGaloisNs1088 g} {a : IsPolynomialRingsEqPred490 D.n ℂ} {c : ℂ}
include h
theorem matrix_eq_zero_lem_272 (t : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) = (2 : ℂ) • core_arithmetic_le_lem_14 ℂ b (mvpoly_poly_eq_lem_10 (π τ)) := by
  rw [h.artinGaloisDef_132 τ t, ← map_smul, ← map_smul, toC]
  exact (matrix_eq_lem_768 ofRealHom _).trans (congrArg _ (funext fun i => by simp [mvpoly_poly_eq_lem_10]))
theorem matrix_linear_eq_zero_of_det_lem (l1 : MatrixLinearNs2372.coefficientNorm) (t : τ ∈ absDef_314 g) (w : ConvexMeasureNs1494 (π τ) c a) {B : Matrix (MatrixLinearNs2372.artinGaloisDef_1040 g) (Fin g) ℂ} (e : toC (artinGaloisDef_132 τ) * B = c • B)
    (c2 : c * c = -1) : core_arithmetic_le_lem_14 ℂ b a * B = 0 := by
  have j : toC (artinGaloisDef_132 τ) * toC (artinGaloisDef_132 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (artinGaloisDef_132 τ) * core_arithmetic_le_lem_14 ℂ b a = core_arithmetic_le_lem_14 ℂ b a * toC (artinGaloisDef_132 τ) + (2 * c) • core_arithmetic_le_lem_14 ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, PolynomialRingsNs280.artinGaloisDef_152, h.toArtinGaloisFramesNs.matrix_linear_le_of_matrix_lem_2, matrix_eq_zero_lem_272 h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (artinGaloisDef_132 τ) * (core_arithmetic_le_lem_14 ℂ b a * B) = (3 * c) • (core_arithmetic_le_lem_14 ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (artinGaloisDef_132 τ) * (toC (artinGaloisDef_132 τ) * (core_arithmetic_le_lem_14 ℂ b a * B)) = (3 * c) • (3 * c) • (core_arithmetic_le_lem_14 ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem artin_galois_iff_lem_538 (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_4034 : MatrixLinearNs2372.PolynomialRingsNs2206) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (t : τ ∈ absDef_314 g) : ∃ Λ : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ,
    ∀ τ' ∈ absDef_314 g, ∀ Y, τ' * (1 + Y) = τ + IsPolynomialRingsExistsPred102 τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := CoreArithmeticNs192.MatrixLinearNs1270.matrix_linear_eq_lem_862 t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.artinGaloisDef_152 (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (matrixDef_106 τ) ∘ₗ core_arithmetic_le_lem_14 ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.toArtinGaloisFramesNs.lin_indep_inj_eq_lem_2 (by
      have e' := matrix_linear_eq_zero_of_det_lem h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change core_arithmetic_le_lem_14 ℂ b a * matrixDef_106 τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := core_arithmetic_le_lem_4034 g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (core_arithmetic_le_lem_14 ℂ b a)] at e e' ⊢
      rw [matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (core_arithmetic_le_lem_14 ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (matrixDef_106 (IsPolynomialRingsExistsPred102 τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := matrix_linear_eq_zero_of_det_lem h l1 t' (s.2 ▸ matrix_linear_eq_lem_9022 s.1 _) (CoreArithmeticNs192.MatrixLinearNs1270.matrix_linear_eq_lem_862 t').1 I_mul_I
  have o : matrixDef_106 τ' * (1 + Y) = matrixDef_106 τ + matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * Y := by
    rw [matrixDef_106, matrixDef_106, matrixDef_106, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (MatrixLinearNs2372.artinGaloisDef_1040 g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [matrix_linear_eq_lem_8168 w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← matrix_eq_zero_lem_272 h t, ← matrix_eq_zero_lem_272 h t'] at k
  rw [Matrix.sub_mul, (CoreArithmeticNs192.MatrixLinearNs1270.matrix_linear_eq_lem_862 t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, matrix_linear_eq_zero_of_det_lem h l1 t w e2 c2, Matrix.zero_mul] at k
  change core_arithmetic_le_lem_14 ℂ b (D.co (π τ) (π τ')) * matrixDef_106 τ = matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end MixedShimura.ConvexMeasureNs386
