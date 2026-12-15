import Proofs.MatrixLinear.E7MatrixEq2868
import Proofs.CoreArithmetic.PolynomialRingsNs606CoreArithmeticEq
import Proofs.LinearRecurrence.RMvpolyPolyCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 PureShimura.PolynomialRingsNs606.R
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {l : ℕ} [Fact l.Prime] {S : WittSubspaceNs1120} {D D₁ : PolynomialRingsNs280} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {C : D.LinearRecurrenceNs6}
variable (l C k y) in
def abs_exists_lem_148 : CoreArithmeticNs2466 D.n (IsAbsIffPred30 l) := Submodule.span (IsAbsIffPred30 l) ((algebraMap ℚ_[l] (IsAbsIffPred30 l) ∘ ·) '' (sum_eq_lem_6 l C k y : Set _))
theorem submodule_mem_lem_214 {a} (h : a ∈ sum_eq_lem_6 l C k y) : abelian_heights_le_lem_112 l ∘ a ∈ abs_exists_lem_148 l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem submodule_mem_lem_388 {g : CoreArithmeticNs1920 D.n ℚ_[l]} (h : ∀ a ∈ sum_eq_lem_6 l C k y, g *ᵥ a ∈ sum_eq_lem_6 l C k y) : ∀ v ∈ abs_exists_lem_148 l k y C, g.map (abelian_heights_le_lem_112 l) *ᵥ v ∈ abs_exists_lem_148 l k y C :=
  (Submodule.span_le (p := (abs_exists_lem_148 l k y C).comap (g.map (abelian_heights_le_lem_112 l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ sum_eq_lem_322 (abelian_heights_le_lem_112 l) g a⟩
theorem matrix_linear_le_lem_1210 {X} (c : X ∈ coeff_eq_lem_6 D.L (IsAbsIffPred30 l)) : ∀ v ∈ abs_exists_lem_148 l k y C, X *ᵥ v ∈ abs_exists_lem_148 l k y C :=
  submodule_eq_zero_lem_16 (fun ω w => matrix_eq_lem_874 (abelian_heights_le_lem_112 l) ω ▸ submodule_mem_lem_388 (matrix_linear_mem_lem_684 (mvpoly_poly_eq_lem_914.1 w))) c
theorem submodule_le_lem_230 (MatrixLinearSizeNs : IsMatrixLinearLtPred) : abs_exists_lem_148 l k y C ≤ matrix_linear_prop_lem_2132 D.L (abs_exists_lem_148 l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.matrix_linear_iff_lem_1104.2 fun v w => by
  have := submodule_mem_lem_388 (E7.matrix_linear_iff_lem_1104.1 (matrix_linear_le_lem_36 MatrixLinearSizeNs u)) v w
  rwa [matrix_sum_eq_lem_132, show abelian_heights_le_lem_112 l ∘ a = _ from e] at this
theorem matrix_linear_mem_lem_1292 (primeDef_224 : IsPrimeExistsPred16) (IsMvpolyPolyCoeffEventuallyPred : IsPrimeNePred6 S) (IsCoreArithmeticExistsPred526 : Top.ArtinGaloisNs1640 D U) (cr : CoreArithmeticNs3740.ArtinGaloisNs72 D) (mt : D.submoduleDef_14 y = U) (mvpolyPolySumDef_62 : MatrixLinearNs2886 D y U) (integrable_deriv_eq_of_cont_lem : (S.C D).ArtinGaloisNs846 k y)
    (core_arithmetic_le_lem_4224 : ¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) (a) : a ∈ sum_eq_lem_6 l (S.C D) k y :=
  linear_recurrence_mem_of_submodule_lem_6 (B := IsAbsIffPred30 l) ((linear_recurrence_eq_lem_158 D.mem (V := abs_exists_lem_148 l k y (S.C D)) fun ε c i d x => submodule_le_lem_178 (fun _ u => matrix_linear_le_lem_1210 c _ (submodule_mem_lem_214 u))
    (((IsMvpolyPolyCoeffEventuallyPred D U y k l ε IsCoreArithmeticExistsPred526 cr mt mvpolyPolySumDef_62 integrable_deriv_eq_of_cont_lem ⟨i, mvpoly_poly_eq_lem_914.1 c, d⟩).resolve_right fun ⟨h_step_hyp_13098, a, h, h_step_hyp_41076, _, _, a0, ht, hl, polynomial_rings_exists_of_coeff_lem_6⟩ => polynomial_rings_exists_of_coeff_lem_6 (primeDef_224 D l ε h_step_hyp_13098 a
      (submodule_le_lem_178 (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h h_step_hyp_41076 y integrable_deriv_eq_of_cont_lem.1 (matrix_linear_le_lem_2214 cr) core_arithmetic_le_lem_4224 ⟨i, mvpoly_poly_eq_lem_914.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem artin_galois_le_lem_3720 {α : MatrixLinearNs898 D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : CombinatoricsGraphNs978 D₁.n D.n K, ψ * mvpolyPolyMvpolyDef_106 K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨mvpolyPolyMvpolyDef_106 K (LinearMap.toMatrix' f), (matrix_eq_lem_2100 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans matrix_eq_lem_1778)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem finrankSubmoduleDef_8 (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (primeDef_224 : IsPrimeExistsPred16) (IsMvpolyPolyCoeffEventuallyPred : IsPrimeNePred6 S) (matrix_linear_prop_lem_1024 : PolynomialRingsNs606.IsArtinGaloisExistsPred26) (hm : IsFinrankExistsPred122 S) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (matrix_linear_le_lem_2338 : IsPolynomialRingsNeZeroPred D)
    (t : D.CoreArithmeticNs236 ⊤ y) (mt : D.submoduleDef_14 y = ⊤) (integrable_deriv_eq_of_cont_lem : (S.C D).ArtinGaloisNs846 k y) (deriv_norm_integral_le_lem : ¬ MatrixLinearNs1250 D ⊤ y) (a) : a ∈ sum_eq_lem_6 l (S.C D) k y := by
  obtain ⟨D₂, ι, X, IsCoreArithmeticExistsPred526, cr, complexAnalyticDef_134⟩ := matrix_linear_prop_lem_1024 D matrix_linear_le_lem_2338 fun ⟨_, _, ⟨c⟩⟩ => deriv_norm_integral_le_lem (matrix_linear_eq_lem_13694 on c integrable_deriv_eq_of_cont_lem.1)
  have hι : D.Hom D₂ ι := ⟨complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1⟩
  have logHeightFinrankDef_2 : Top.U.MatrixLinearNs2806 D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from complexAnalyticDef_134.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := matrix_linear_exists_lem_484 integrable_deriv_eq_of_cont_lem
  obtain ⟨k', linear_recurrence_eq_lem_486, -, core_arithmetic_le_lem_2850, -⟩ := (hm D D₂ ι hι).choose_spec y k η integrable_deriv_eq_of_cont_lem hη
  have core_arithmetic_le_lem_4728 := E7.val_le_lem_136 integrable_deriv_eq_of_cont_lem linear_recurrence_eq_lem_486 core_arithmetic_le_lem_2850.2.1
  have log_sum_prod_exists_lem : D₂.submoduleDef_14 (coreArithmeticDef_224 ι y) = LinearMap.range ι.mulVecLin := le_antisymm (matrix_linear_le_lem_1848 ⟨core_arithmetic_le_lem_2850.1, IsCoreArithmeticExistsPred526.1.1, by
    rw [← Submodule.map_top, submodule_mem_lem_98]; exact ⟨y, matrix_linear_mem_lem_2534, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact matrix_linear_le_lem_2342 hι integrable_deriv_eq_of_cont_lem.1)
  have mvpolyPolySumDef_62 : MatrixLinearNs2886 D₂ (coreArithmeticDef_224 ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (matrix_linear_eq_lem_2702 hι integrable_deriv_eq_of_cont_lem.1).matrix_linear_eq_zero_lem_1696 t, fun z => matrix_linear_le_lem_2338.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((matrix_linear_le_lem_2338.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2]
      exact submodule_iff_lem_46.1 (matrix_linear_le_lem_1848 (matrix_linear_le_lem_222 v.1.1) (log_sum_prod_exists_lem.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := artin_galois_le_lem_3720 inj ℚ_[l]
  have e : derivMvpolyPolyDef_2 ι ℚ_[l] *ᵥ ((matrix_linear_mem_lem_2370 D₂.L ℚ_[l])⁻¹ * ψᵀ * matrix_linear_mem_lem_2370 D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, derivMvpolyPolyDef_2, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (matrix_linear_mem_lem_2370 D₂.L _), mul_nonsing_inv _ (det_ne_zero_lem_14 D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine submodule_le_lem_248 (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (matrix_linear_mem_lem_1292 primeDef_224 IsMvpolyPolyCoeffEventuallyPred IsCoreArithmeticExistsPred526 cr log_sum_prod_exists_lem mvpolyPolySumDef_62 core_arithmetic_le_lem_2850 (fun ⟨_, _, ⟨c⟩⟩ => deriv_norm_integral_le_lem ((matrix_linear_eq_lem_2702 hι integrable_deriv_eq_of_cont_lem.1).IsConvexMeasureIffPred
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (matrix_linear_eq_lem_13694 on c core_arithmetic_le_lem_2850.1))) _)
  obtain ⟨u, p⟩ := (matrix_linear_lt_lem_352 D _ k' y core_arithmetic_le_lem_4728).2.1 σ f
  obtain ⟨g, tg⟩ := norm_le_lem_530 (l := l) p
  have m : g ∈ IsAbsExistsPred234 l (S.C D) k y := matrix_linear_mem_lem_2738 linear_recurrence_eq_lem_486 ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_eq_lem_966 matrixLinearDef_580 hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => convex_measure_eq_lem_3074 logHeightFinrankDef_2 mvpoly_poly_eq_lem_1986.1 polynomial_rings_eq_lem_4406 x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := tensor_liouville_eq_lem_782 D.mem i (matrix_linear_eq_lem_9074 m) polynomial_rings_eq_lem_3516 s
  obtain rfl : b = mvpolyPolyMvpolyDef_106 _ ι *ᵥ a₁ := matrix_inj_exists_lem D₂.mem (ext_iff_mulVec.2 (linear_recurrence_mem_lem_136 (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (mvpolyPolyMvpolyDef_106 _ ι *ᵥ a₁)).mulVecLin) fun v => submodule_mem_lem_290 (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (mvpolyPolyMvpolyDef_106 _ ι *ᵥ a₁) *ᵥ _
      rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_eq_lem_2606 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 c)), ← matrix_eq_lem_2606 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 c)), ← (logHeightFinrankDef_2.matrix_det_eq_lem_2 _).matrix_linear_le_of_matrix_lem_2, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (complexAnalyticDef_134.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact submodule_eq_zero_lem_16 (fun ω w => matrix_linear_mem_lem_684 (mvpoly_poly_eq_lem_914.1 w)) (matrix_linear_mem_lem_2046 logHeightFinrankDef_2 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem finrankSubmoduleDef_2 (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (primeDef_224 : IsPrimeExistsPred16) (IsMvpolyPolyCoeffEventuallyPred : IsPrimeNePred6 S) (X : PolynomialRingsNs606.Ext S) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (ex : MatrixLinearNs2246 D U y) (mvpolyPolySumDef_62 : MatrixLinearNs2886 D y U)
    (integrable_deriv_eq_of_cont_lem : (S.C D).ArtinGaloisNs846 k y) : ∃ (D₁ : PolynomialRingsNs280) (φ : MatrixLinearNs898 D₁ D), Top.U.MatrixLinearNs2806 D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : CoreArithmeticNs2466 D₁.n ℚ_[l], (∀ ω ∈ coeff_eq_lem_6 D₁.L ℚ, ∀ g ∈ IsAbsExistsPred234 l (S.C D) k y, ∀ a a₁, MatrixLinearNs1324 D.L g a →
        ad D.L ℚ_[l] a * mvpolyPolyMvpolyDef_106 ℚ_[l] φ = mvpolyPolyMvpolyDef_106 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → mvpolyPolyMvpolyDef_106 _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, matrix_linear_le_lem_2338, em, hx, hy, hk⟩ := X.IsCoreArithmeticExistsPred526.2.2.1 D U y mvpolyPolySumDef_62
  obtain ⟨k', linear_recurrence_eq_lem_486, core_arithmetic_le_lem_4728, hk⟩ := hk k integrable_deriv_eq_of_cont_lem
  have logHeightFinrankDef_2 : Top.U.MatrixLinearNs2806 D₁.L D.L (MatrixLinearNs806.matrixMatrixDef_106 φ) := linear_recurrence_prop_of_matrix_lem (Int.castRingHom ℚ) em.2
  have polynomial_rings_eq_lem_3886 : LinearMap.range (MatrixLinearNs806.matrixMatrixDef_106 φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := core_arithmetic_exists_lem_586 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← matrix_linear_eq_of_matrix_lem_974]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := core_arithmetic_exists_lem_586 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨submoduleDef_248 B, (matrix_linear_eq_of_matrix_lem_974 φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, MatrixLinearNs806.matrixMatrixDef_106 φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((matrix_linear_le_lem_2338.2 (LinearMap.ker (MatrixLinearNs806.matrixMatrixDef_106 φ).mulVecLin) fun x z u =>
    (logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2 x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => mvpolyPolySumDef_62.1.2 (by
      rw [← polynomial_rings_eq_lem_3886, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.matrixMatrixDef_34 φ = submoduleMatrixMatrixDef_2 (MatrixLinearNs806.matrixMatrixDef_106 φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : CoreArithmeticNs1732 D₁ D ⊤ (MatrixLinearNs806.matrixMatrixDef_106 φ) D₁.y₀ y := ⟨integrable_deriv_eq_of_cont_lem.1, fun x _ => ⟨fun x' _ => logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2 x x', by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← matrix_eq_lem_1592, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((logHeightFinrankDef_2.matrix_det_eq_lem_2 ℝ).matrix_linear_le_of_matrix_lem_2 D₁.y₀ (matrix_linear_prop_of_prime_lem_26 x)).symm⟩⟩
  obtain ⟨β, mvpoly_poly_eq_lem_1986, r2⟩ := r1.symm ⟨core_arithmetic_le_lem_4728.1, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩ fun a _ => inj a
  rw [Submodule.map_top, polynomial_rings_eq_lem_3886] at r2
  have mt : D₁.submoduleDef_14 D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.cen U, ad D.L ℚ (MatrixLinearNs806.matrixMatrixDef_106 φ *ᵥ b) *ᵥ c = 0 := fun b c u => matrix_linear_iff_lem_1120.1 u _ (polynomial_rings_eq_lem_3886.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (matrix_linear_le_lem_1848 (V := (D₁.submoduleDef_14 D₁.y₀).map (MatrixLinearNs806.matrixMatrixDef_106 φ).mulVecLin ⊔ D.cen U) ⟨integrable_deriv_eq_of_cont_lem.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', matrix_eq_lem_1910 c, cs b' c v, neg_zero,
          add_zero, zero_add, ← logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2]
        exact Submodule.add_mem_sup ⟨_, (matrix_linear_eq_lem_13516 core_arithmetic_le_lem_4728.1).2.1 b u b' u', rfl⟩ (matrix_linear_iff_lem_1120.2 fun x w => by
          rw [matrix_linear_eq_lem_128, matrix_linear_iff_lem_1120.1 v x w, matrix_linear_iff_lem_1120.1 v' x w, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]), by
        rw [matrix_linear_eq_lem_5590, submodule_mem_lem_98, ← add_sub_cancel (submoduleMatrixMatrixDef_2 (MatrixLinearNs806.matrixMatrixDef_106 φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (matrix_linear_eq_lem_13516 core_arithmetic_le_lem_4728.1).2.2, rfl⟩ (matrix_linear_iff_lem_1038.2 fun x w => ?_)
        rw [← polynomial_rings_eq_lem_3886, ← Submodule.map_top, submodule_mem_lem_98] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [matrix_eq_lem_1910, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (polynomial_rings_eq_lem_3886.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [logHeightFinrankDef_2.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, show MatrixLinearNs806.matrixMatrixDef_106 φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have submoduleDef_184 : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, polynomial_rings_eq_lem_3886.le ⟨a, rfl⟩, mvpoly_poly_eq_lem_1986 a trivial⟩
  obtain ⟨ψ, i⟩ := artin_galois_le_lem_3720 inj ℚ_[l]
  refine ⟨D₁, _, logHeightFinrankDef_2, polynomial_rings_eq_lem_3886, fun V h b => submodule_le_lem_248 (fun ω w g₁ m a₁ s => ?_) (finrankSubmoduleDef_8 on matrixLinearDef_580 matrix_linear_lt_lem_352 primeDef_224 IsMvpolyPolyCoeffEventuallyPred X.IsCoreArithmeticExistsPred526.1 X.IsCoreArithmeticExistsPred526.2.1 matrixLinearDef_900 matrix_linear_le_lem_2338 (submoduleDef_184 ▸ r2.matrix_linear_eq_zero_lem_1696 ex.1) mt core_arithmetic_le_lem_4728
    (fun s => (polynomial_rings_iff_of_ideal_lem.1 ex).2.2 U le_rfl mvpolyPolySumDef_62.1.2 ex.1 (r2.IsConvexMeasureIffPred (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (matrix_linear_lt_lem_352 D _ k y integrable_deriv_eq_of_cont_lem).2.1 σ fun a v => f a (linear_recurrence_eq_lem_486 v)
    obtain ⟨g, t⟩ := norm_le_lem_530 (l := l) p
    have m' : g ∈ IsAbsExistsPred234 l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (linear_recurrence_eq_lem_486 v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (matrixLinearDef_900 _ D.L l g ⟨_, D.mem⟩ (matrix_linear_eq_lem_1606 m')).1
    obtain ⟨a', s₁, r⟩ := tensor_liouville_eq_lem_782 D₁.mem i (matrix_linear_eq_lem_9074 m) (by
      rw [matrix_norm_le_lem_2]; exact (MatrixLinearSizeNs2.mul t (.const φ)).eq ((MatrixLinearSizeNs2.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (artinGaloisDef j)) s'
    obtain ⟨c, -, rfl⟩ := ((matrixLinearDef_900 _ D₁.L l _ ⟨_, D₁.mem⟩ (matrix_linear_eq_lem_1606 m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (mvpoly_poly_eq_lem_914.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := polynomial_rings_eq_lem_3886.ge u
    rw [(mvpoly_poly_eq_lem_1986 a trivial).symm.trans z, map_zero]
end PureShimura.E7
