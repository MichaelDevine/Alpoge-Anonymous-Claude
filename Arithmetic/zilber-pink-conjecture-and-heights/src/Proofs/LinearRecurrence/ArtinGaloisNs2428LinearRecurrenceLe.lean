import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.MatrixLinear.ArtinGaloisNs2428ComplexAnalyticEq
import Proofs.MatrixLinear.ArtinGaloisNs1516MvpolyPolyMvpoly
import Proofs.MatrixLinear.CoreArithmeticNs2332Small

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Submodule
open Module.End (eigenspace mem_eigenspace_iff)
open scoped PureShimura.N.CoreArithmeticNs3758
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}

theorem linear_recurrence_le_lem {m : ℕ} (S : Subfield ℂ) (ρ : IsPolynomialRingsEqPred490 H.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 m ℂ) (h : ∀ u v, ρ (ad H.L ℂ u *ᵥ v) = ρ u * ρ v - ρ v * ρ u) {y : IsPolynomialRingsEqPred490 H.n ℂ}
    (c : ad H.L ℂ y ^ 3 = -ad H.L ℂ y) : (ρ y * ρ y).trace ∈ S := by
  have ev : ∀ μ v, v ≠ 0 → ρ y *ᵥ v = μ • v → I * μ ∈ S := fun μ v v0 e => by
    let W := ⨆ ν ∈ {ν | I * (ν - μ) ∈ S}, eigenspace (ρ y).mulVecLin ν
    have m : ∀ ν w, I * (ν - μ) ∈ S → ρ y *ᵥ w = ν • w → w ∈ W := fun ν w a b =>
      mem_iSup_of_mem ν (mem_iSup_of_mem a (mem_eigenspace_iff.2 b))
    obtain ⟨P, p1, p2⟩ := proj W
    have pp : P * P = P := by simpa using p2 1 fun _ k => by rwa [one_mulVec]
    have sh : ∀ x a, I * a ∈ S → ad H.L ℂ y *ᵥ x = a • x → P * ρ x * P = ρ x * P := fun x a s k => p2 _ fun w u =>
      (iSup₂_le fun ν n w u => m (ν + a) (ρ x *ᵥ w) (by rw [add_sub_right_comm, mul_add]; exact add_mem n s) (by
        have := h y x
        rw [k, map_smul, eq_sub_iff_add_eq] at this
        rw [mulVec_mulVec, ← this, add_mulVec, smul_mulVec, ← mulVec_mulVec, show ρ y *ᵥ w = ν • w from mem_eigenspace_iff.1 u,
          mulVec_smul, add_smul, add_comm]) : W ≤ W.comap (ρ x).mulVecLin) u
    have st : ∀ x, P * ρ x * P = ρ x * P := fun x => by
      have k := congrArg (· *ᵥ x) c
      simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at k
      have s : ∀ a : ℂ, a * a = -1 → I * a ∈ S → _ := fun a q s => sh (ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x + a • ad H.L ℂ y *ᵥ x) a s (by
        rw [mulVec_add, k, mulVec_smul, smul_add, smul_smul, q, neg_one_smul, add_comm])
      have s0 := sh (x + ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x) 0 (by simp) (by rw [mulVec_add, k, add_neg_cancel, zero_smul])
      have s1 := s I I_mul_I (by simp)
      have s2 := s (-I) (by simp) (by simp)
      simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at s0 s1 s2
      linear_combination (norm := module) s0 - (2⁻¹ : ℂ) • s1 - (2⁻¹ : ℂ) • s2
    have t0 : (ρ y * P).trace = 0 := abs_eq_lem_542 ((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ρ)) (fun u v => by
      change trace (ρ _ * P) = 0
      rw [h, sub_mul, trace_sub, mul_assoc, mul_assoc, ← st v, ← st u, mul_assoc P, mul_assoc P, ← mul_assoc, ← mul_assoc (ρ v),
        trace_mul_comm, sub_self]) y
    have t1 : P.trace = Module.finrank ℂ W := (trace_toLin'_eq P).symm.trans (LinearMap.IsProj.trace
      ⟨fun x => (p1 _).1 ((mulVec_mulVec ..).trans (congrArg (· *ᵥ x) pp)), fun x k => (p1 x).2 k⟩)
    have t2 : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, m μ v (by simp) e⟩, fun k => v0 (congrArg Subtype.val k)⟩).ne'
    have matrix_linear_le_lem_2088 : (ρ y * P - μ • P).trace ∈ S.toAddSubgroup.comap (AddMonoidHom.mulLeft I) := by
      rw [trace_eq_sum_roots_charpoly]
      refine multiset_sum_mem _ fun ν k => by_contra fun n => ?_
      obtain ⟨w, polynomial_rings_lt_lem_158, k⟩ := matrix_linear_exists_of_poly_lem.1 k
      have n0 : ν ≠ 0 := fun z => n (z ▸ zero_mem _)
      have f : P *ᵥ w = w := smul_right_injective _ n0 (show ν • _ = ν • _ by
        rw [← mulVec_smul, ← k, mulVec_mulVec, mul_sub, ← mul_assoc, st, mul_smul_comm, pp])
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, f, sub_eq_iff_eq_add, ← add_smul] at k
      exact polynomial_rings_lt_lem_158 (disjoint_def.1 ((Module.End.eigenspaces_iSupIndep (ρ y).mulVecLin).disjoint_biSup (x := ν + μ)
        (y := {ν | I * (ν - μ) ∈ S}) fun z => n (by simpa using z)) w (mem_eigenspace_iff.2 k) ((p1 w).1 f))
    rw [trace_sub, t0, trace_smul, t1] at matrix_linear_le_lem_2088
    have := S.div_mem (neg_mem (show I * _ ∈ S from matrix_linear_le_lem_2088)) (natCast_mem S (Module.finrank ℂ W))
    rwa [zero_sub, mul_neg, neg_neg, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ t2] at this
  rw [trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun ν k => ?_
  obtain ⟨w, polynomial_rings_lt_lem_158, k⟩ := matrix_linear_exists_of_poly_lem.1 k
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self ν
  have : I * s ∈ S := by
    by_cases z : ρ y *ᵥ w + s • w = 0
    · simpa using ev (-s) w polynomial_rings_lt_lem_158 (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z)
    · exact ev s _ z (by rw [mulVec_add, mulVec_mulVec, k, mulVec_smul, smul_add, smul_smul, add_comm])
  rw [show s * s = -(I * s * (I * s)) by linear_combination s * s * I_mul_I]
  exact neg_mem (mul_mem this this)
theorem linear_recurrence_eq_lem_644 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) {y : IsPolynomialRingsEqPred490 H.n ℝ} (c : ad H.L ℝ y ^ 3 = -ad H.L ℝ y) :
    ∃ q : ℚ, (submoduleMatrixMatrixDef_2 φ *ᵥ y) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ y = q := by
  have hc : ∀ Z, ad D.L ℂ ((submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ Z) * (submoduleMatrixMatrixDef_2 φ).map ofReal = (submoduleMatrixMatrixDef_2 φ).map ofReal * ad H.L ℂ Z := fun Z => by
    obtain ⟨u, v, rfl⟩ := prod_mem_of_submodule_lem_12 Z
    have r : ∀ x, ad D.L ℂ (mvpoly_poly_eq_lem_10 (submoduleMatrixMatrixDef_2 φ *ᵥ x)) * (submoduleMatrixMatrixDef_2 φ).map ofReal = (submoduleMatrixMatrixDef_2 φ).map ofReal * ad H.L ℂ (mvpoly_poly_eq_lem_10 x) :=
      fun x => by rw [matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, complex_analytic_eq_of_mvpoly_poly_lem_2 a]
    rw [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158]
    exact matrix_eq_lem_650 (r u) (matrix_eq_lem_384 I (r v))
  obtain ⟨q, e⟩ := linear_recurrence_le_lem (Rat.castHom ℂ).fieldRange (matrixDef_478 D.L ℂ ∘ₗ ((submoduleMatrixMatrixDef_2 φ).map ofReal).mulVecLin) (fun u v =>
    (congrArg (ad D.L ℂ) (matrix_linear_eq_zero_lem_964 (hc u) v).symm).trans (matrix_linear_eq_lem_4996 _ _)) (y := mvpoly_poly_eq_lem_10 y) (by
      rw [matrix_eq_lem_400]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans ((congrArg _ c).trans (map_neg ofRealHom.mapMatrix _)))
  refine ⟨q, ofReal_injective ?_⟩
  change (q : ℂ) = (ad D.L ℂ (_ *ᵥ _) * ad D.L ℂ (_ *ᵥ _)).trace at e
  rw [matrix_linear_eq_lem_12614, ofReal_ratCast, e, ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, ← matrix_eq_lem_2202]
  simp [trace]
theorem matrix_linear_eq_lem_7690 : IsSumEqPred50 := fun H D φ s a => by
  have u := (det_ne_zero_lem_14 (R := ℚ) H.mem).isUnit
  obtain ⟨ω, e⟩ : ∃ ω, PureShimura.matrix_linear_mem_lem_2370 H.L ℚ * ω = φᵀ * PureShimura.matrix_linear_mem_lem_2370 D.L ℚ * φ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have w : ω ∈ PureShimura.W.IsMvpolyPolyExistsPred54 H := fun z => ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, e, ← neg_inj, ← neg_mul (_ * _) ω, ← matrix_linear_eq_lem_290, mul_assoc _ _ ω, e, Matrix.mul_assoc _ φ, a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, a, transpose_mul, Matrix.mul_assoc φᵀ,
      Matrix.mul_assoc φᵀ _ᵀ, matrix_linear_eq_lem_290, Matrix.mul_neg, Matrix.neg_mul])
  obtain ⟨r, f, p, f1, -⟩ := PureShimura.CoreArithmeticNs3740.A.sum_exists_lem_242 H
  obtain ⟨i, n⟩ : ∃ i, f i *ᵥ H.y₀ ≠ 0 := by_contra fun k => s.1 (by
    rw [← one_mulVec H.y₀, ← f1, sum_mulVec]; exact Finset.sum_eq_zero fun i _ => by_contra fun n => k ⟨i, n⟩)
  obtain ⟨c, hc⟩ := (p i).2.2.2 _ (MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_3490 w)
  have IsCoreArithmeticLtPred24 : ad H.L ℝ (f i *ᵥ H.y₀) ^ 3 = -ad H.L ℝ (f i *ᵥ H.y₀) := by
    rw [(p i).1.ad, Commute.mul_pow ((p i).1 _).symm, H.mem.1, pow_three, (p i).2.1, (p i).2.1, mul_neg]
  have linear_recurrence_eq_lem_476 := (matrix_linear_le_lem_368 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).combinatorics_graph_lt_lem n
  rw [MatrixLinearNs1676.ArtinGaloisNs1516.matrix_linear_le_lem_390 (show ad H.L ℝ H.y₀ *ᵥ _ = 0 by rw [mulVec_mulVec, (p i).1, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero])] at linear_recurrence_eq_lem_476
  replace hc : submoduleMatrixMatrixDef_2 ω *ᵥ f i *ᵥ H.y₀ = c • f i *ᵥ H.y₀ := by rw [mulVec_mulVec, hc, smul_mulVec]
  generalize f i *ᵥ H.y₀ = y at n IsCoreArithmeticLtPred24 linear_recurrence_eq_lem_476 hc
  obtain ⟨q, h⟩ := linear_recurrence_eq_lem_644 a IsCoreArithmeticLtPred24
  obtain ⟨q', h'⟩ := linear_recurrence_eq_lem_644 (φ := (1 : CoreArithmeticNs1920 H.n ℚ)) (fun x => by simp) IsCoreArithmeticLtPred24
  rw [matrix_eq_lem_870, one_mulVec] at h'
  replace h : y ⬝ᵥ ((submoduleMatrixMatrixDef_2 φ)ᵀ * PureShimura.matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 φ) *ᵥ y = q := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose, h]
  rw [← MatrixLinearNs1676.ArtinGaloisNs1516.matrix_ne_zero_lem_12, show (submoduleMatrixMatrixDef_2 φ)ᵀ = submoduleMatrixMatrixDef_2 φᵀ from rfl, ← matrix_eq_lem_2850,
    ← matrix_eq_lem_2850, ← e, matrix_eq_lem_2850, MatrixLinearNs1676.ArtinGaloisNs1516.matrix_ne_zero_lem_12, ← mulVec_mulVec, hc, mulVec_smul, dotProduct_smul, h'] at h
  obtain rfl : c = (q / q' : ℚ) := by
    rw [Rat.cast_div]; exact eq_div_of_mul_eq (h' ▸ neg_ne_zero.1 linear_recurrence_eq_lem_476.ne') h
  refine ⟨q / q', ?_⟩
  rw [← e, show ω = (q / q') • 1 from sub_eq_zero.1 (by_contra fun z => n (Top.MatrixLinearNs2288.inj_eq_zero_lem_12 (LinearMap.ker_eq_bot.2 (MatrixLinearNs1676.ArtinGaloisNs1516.inj_eq_lem_78 s
    (MatrixLinearNs1676.ArtinGaloisNs1516.computable_eq_lem_108 w fun x => by simp) z)) (show submoduleMatrixMatrixDef_2 _ *ᵥ y = submoduleMatrixMatrixDef_2 _ *ᵥ 0 by
      rw [sub_eq_add_neg, ← neg_smul, MatrixLinearNs1676.ArtinGaloisNs1516.matrix_eq_lem_938, MatrixLinearNs1676.ArtinGaloisNs1516.polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_870, add_mulVec, hc, smul_mulVec, one_mulVec, mulVec_zero,
        Rat.cast_neg, neg_smul, add_neg_cancel]))), mul_smul_comm, mul_one]

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
