import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.MatrixLinear.ComplexAnalyticNs6CoreArithmeticLe
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.ComplexAnalyticNs14
open Matrix Complex PureShimura.H PureShimura.ComplexAnalyticNs6 PureShimura.ComplexAnalyticNs6.MatrixLinearNs770 PureShimura.L Kronecker
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs994 PolynomialRingsNs2000 convexMeasureDef_96 deriv_eq_of_diff_matrix_lem_4)

def pull {g g₀ : CoreArithmeticNs1034} {p : Type} [Fintype p] [DecidableEq p] (R : AnalyticMatrixStruct g₀ p) (π : IsMultiplicativeSpectrumPoint g →* IsMultiplicativeSpectrumPoint g₀) (f : complexAnalyticDef_90 g → complexAnalyticDef_90 g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (complexAnalyticDef_36 γ v) = complexAnalyticDef_36 (π γ) (f v)) : AnalyticMatrixStruct g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  matrix_linear_eq_lem_6810 := ⟨fun i j v h => (R.matrix_linear_eq_lem_6810.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.matrix_linear_eq_lem_6810.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [deriv_eq_of_diff_matrix_lem_4 (fun i j => (R.matrix_linear_eq_lem_6810.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      deriv_eq_of_diff_matrix_lem_4 (fun i j => (R.matrix_linear_eq_lem_6810.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * convexMeasureDef_96 ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  submodule_mem_lem_284 β h h' := R.submodule_mem_lem_284 (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem complex_analytic_mem_of_cont_lem (norm_exists_lem_134 : IsDiffExistsPred10) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) {D : PolynomialRingsNs280} {g : CoreArithmeticNs1034} (R : CoreArithmeticInjNs2 D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : AnalyticMatrixStruct g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_2166, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := matrix_linear_eq_lem_1488 D c 3 a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_2166
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.matrix_linear_eq_lem_6810 j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.matrix_linear_eq_lem_6810.1.continuousOn.comp matrix_linear_eq_lem_6810.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ matrix_linear_eq_lem_6810 fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((polynomial_rings_eq_lem_2166.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : PolynomialRingsNs280}
theorem artin_galois_exists_of_submodule_lem {φ : Module.End ℝ (CoreArithmeticNs1920 D.n ℝ)} {Λ : Set (CoreArithmeticNs1920 D.n ℤ)} (h : ∀ y ∈ Λ, φ (submoduleDef_244 y) ∈ submoduleDef_294 Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (submoduleDef_294 Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem matrix_linear_eq_lem_6006 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) *ᵥ y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem polynomial_rings_exists_lem_834 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (c2 : F.ArtinGaloisNs674) {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {U : MatrixLinearNs1520 D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.ArtinGaloisNs1668 U y ∧ B ⊆ D.submoduleAbsDef U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ matrixLinearDef_666 U) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ '' B = B → arithmeticAction γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.ArtinGaloisNs1668 V y ∧ B ⊆ D.submoduleAbsDef V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, submodule_mem_lem_366 fun V a => (a z k).1.2.1, fun x b => submodule_iff_lem_170.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, submodule_iff_lem_170.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (val_fld_3346 D W y).1 (abelianHeightsDef_260 y m).1
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (matrix_linear_iff_lem_238.2 (v1.trans (complexAnalyticDef_38 h)) a1)
  have k := fun z b => complex_analytic_eq_lem_634 D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (abelianHeightsDef_260 z b).1
  simp only [show (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ from funext (matrix_linear_eq_lem_6006 γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (complexAnalyticDef_38 (a := W.map (submoduleDef_162 γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (abelianHeightsDef_260 z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (arithmeticAction γ y) y, (matrixLinearDef_666 W).add_mem_iff_left ((abelianHeightsDef_260 y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (matrix_linear_eq_lem_6006 γ _).symm.trans ((submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVecLin .id)).2
    (fun z b => (matrix_eq_lem_1592 _ z).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f z b))) a2)

theorem lin_indep_exists_lem (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : PolynomialRingsNs2000) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) : IsComplexAnalyticEqPred22 := by
  intro lv core_arithmetic_le_lem_6338 val_fld_3346 complex_analytic_eq_lem_634 c2 norm_exists_lem_134 _ key mon D g R d e _ _ h S Γ polynomial_rings_iff_lem_290 con four
  have IsMatrixLinearLePred76 : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (polynomial_rings_iff_lem_290.mem p m).2 1 (one_mem Γ)
  choose matrix_linear_le_lem_368 H r1 r2 using complex_analytic_mem_of_cont_lem norm_exists_lem_134 matrix_linear_eq_lem_1488 R
  have matrix_deriv_coeff_eq_lem : Continuous (ad D.L ℝ) := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, IsAbsEqPred26 γ.1 p.2).2.1 = arithmeticAction (core_arithmetic_le_lem_14 R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (IsMatrixLinearLePred76 p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → IsPolynomialRingsEqPred490 D.n ℝ) j => arithmeticAction (core_arithmetic_le_lem_14 R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (core_arithmetic_le_lem_14 R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (matrix_linear_le_lem_368 j).comp (continuous_fst.comp continuous_snd).continuousOn IsMatrixLinearLePred76)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (IsMatrixLinearLePred76 p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ core_arithmetic_iff_lem_206 τ m τ' m' => artin_galois_exists_of_submodule_lem fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ γ.2 p m, funext (mv γ p m)⟩
  · refine (submoduleDef_294 Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → IsPolynomialRingsEqPred490 D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * submoduleDef_244 y - submoduleDef_244 y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : AnalyticMatrixStruct g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : CoreArithmeticNs1920 D.n ℝ)ᵀ + (1 : CoreArithmeticNs1920 D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨IsMatrixMatrixLePred2 (H j) (det_sum_exists_lem u1 core_arithmetic_eq_lem_20322 (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have IsCoreArithmeticLePred110 := key g d e h S Γ polynomial_rings_iff_lem_290 con _ R' (Submodule.span ℤ
      ((fun (z : CoreArithmeticNs1920 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : CoreArithmeticNs1920 D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, core_arithmetic_iff_lem_206 ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (matrix_linear_eq_of_matrix_lem_624 _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((submoduleDef_294 Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (submodule_mem_of_matrix_lem_4 Λ (fun z => z) ?_)
    convert IsCoreArithmeticLePred110 using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => submoduleDef_244 y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, matrix_linear_eq_of_matrix_lem_624, fun j => r2 j _ (IsMatrixLinearLePred76 p a),
      fun j => r2 j _ (IsMatrixLinearLePred76 q b), matrix_linear_eq_lem_7996, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false polynomial_rings_iff_lem_290 con
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := polynomial_rings_exists_lem_834 lv core_arithmetic_le_lem_6338 val_fld_3346 complex_analytic_eq_lem_634 c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => matrix_linear_ne_zero_lem_38 _ (core_arithmetic_le_lem_14 R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ core_arithmetic_iff_lem_206 τ m => artin_galois_exists_of_submodule_lem fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, arithmeticAction, arithmeticAction, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (matrix_linear_eq_lem_8980 _).1).trans (one_mulVec _)
  refine (submodule_iff_lem_198 (W := (submoduleDef_294 Λ).comap ((LinearMap.mulRight ℝ (submoduleDef_244 y) - LinearMap.mulLeft ℝ (submoduleDef_244 y)) ∘ₗ matrixDef_478 D.L ℝ))).2
    (fun x a => ?_) ((matrixLinearDef_666 U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → IsPolynomialRingsEqPred490 D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : CoreArithmeticNs1920 D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) * submoduleDef_244 y - submoduleDef_244 y * ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) ∈ submoduleDef_294 Λ
    rw [matrix_eq_lem_2154]
    refine (congrArg (· ∈ submoduleDef_294 Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, core_arithmetic_iff_lem_206 ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact matrix_linear_mem_lem_1776 _ ⟨p, m, rfl⟩

end PureShimura.MatrixLinearNs1216.ComplexAnalyticNs14
