import Proofs.MatrixLinear.IMatrixMem62
import Proofs.WittSubspace.KAbs16
import Proofs.CoreArithmetic.YCoreArithmeticEqPart6
import Proofs.CoreArithmetic.PCount2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G.I
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open NormedSpace (exp)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836)
open scoped N.CoreArithmeticNs3758
open H (combinatoricsGraphDef_36 combinatorics_graph_le_lem_2564 combinatorics_graph_le_lem_676)
open P (schemesCurvesDef_654 polynomial_rings_mem_lem_578 mvpoly_poly_coeff_le_lem_62)
open PolynomialRingsNs1568.K (witt_subspace_eq_lem_688 mvpoly_poly_weighted_homog_eq_lem_16 sum_mem_lem_1720 sum_mem_lem_544 sum_prod_mem_lem_230 witt_subspace_eq_lem_1516)
variable {D : PolynomialRingsNs280} {M k : ℕ}
theorem matrix_linear_eq_of_mvpoly_poly_lem (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (ir : D.IsMvpolyPolyEqZeroPred22 D.X) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (k : ℕ) : ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ),
    LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.ArtinGaloisNs1316 M k) z := by
  obtain ⟨μ, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun (f : {f // D.ArtinGaloisNs1316 M k f}) (y : D.X) => f.1 y
  obtain ⟨r, θ, _, B⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨_ | j, ideal_zmod_eventually_lem, hj⟩ := B.full
  · cases ideal_zmod_eventually_lem
  have : Finite μ := (isEmpty_or_nonempty μ).elim (fun _ => inferInstance) fun ⟨i₀⟩ => by
    choose Q CoreArithmeticNs1878 IsValProdExistsPred using fun i => (hj k _).1 (add_one_mul j k ▸ witt_subspace_eq_lem_688 (mvpoly_poly_weighted_homog_eq_lem_16 (a i₀).2 j) (a i).2)
    refine LinearIndependent.finite (R := ℂ) (f := fun i => (⟨Q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (CoreArithmeticNs1878 i).totalDegree_le⟩ :
      MvPolynomial.restrictTotalDegree (Fin r) ℂ k)) (linearIndependent_iff'.2 fun s g e => linearIndependent_iff'.1 hi s g ?_)
    refine (ir _ _ (a i₀).2.1.1 (sum_mem_lem_544 s fun i _ => sum_mem_lem_1720 (g i) (a i).2).1.1 fun y m => ?_).elim (fun z => absurd
      (funext fun y : D.X => z y.1 y.2) (hi.ne_zero i₀)) fun z => funext fun y => (Finset.sum_apply _ _ _).trans (z y.1 y.2)
    have := congrArg (fun P => MvPolynomial.eval (θ y) P.1) e
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eval, ← IsValProdExistsPred _ y m, mul_left_comm (g _),
      ← Finset.mul_sum, ZeroMemClass.coe_zero, map_zero] at this
    exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left eq_zero_of_pow_eq_zero)
  let e := (Finite.equivFin μ).symm
  refine ⟨_, fun y i => (a (e i)).1 y, hi.comp e e.injective, fun i => (a _).2, fun f m => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.surjective.range_comp _ ▸ hs.ge (Submodule.subset_span ⟨⟨f, m⟩, rfl⟩))
  exact ⟨b, fun y q => (congrFun hb ⟨y, q⟩).symm.trans (Finset.sum_apply _ _ _)⟩

theorem matrix_linear_prop_lem_1800 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (nu : CoreArithmeticNs938) (mvpolyPolyDef_976 : CardStruct10) (core_arithmetic_eq_lem_4108 : IsCardExistsPred132) (galois_mem_lem : IsSubmoduleLogSumExistsPred) (up : IsFinrankLePred84) (matrix_linear_eq_lem_8260 : IsDetCardNormExistsPred) :
    CoreArithmeticNs3740.IsTensorLiouvilleExistsPred30 := fun n => by
  obtain ⟨c₂, k, linear_recurrence_eq_lem_476, matrixLinearDef_166⟩ := norm_exists_lem_70 sum_eq_lem_2258 nu mvpolyPolyDef_976 galois_mem_lem (P.core_arithmetic_eq_lem_2154 combinatoricsGraphDef_36 matrix_linear_le_lem_368) n
  obtain ⟨c₁, core_arithmetic_eq_lem_4108⟩ := (core_arithmetic_eq_lem_4108 n).choose_spec 1 n
  refine ⟨(1 + c₁ * c₂) * n ^ 2 + k, fun D X l sp dX M M0 LinearRecurrenceNs110 => ?_⟩
  obtain ⟨𝒯, -, core_arithmetic_eq_lem_4108⟩ := core_arithmetic_eq_lem_4108 D X l sp dX l
  obtain ⟨Φ, matrixLinearDef_166⟩ := matrixLinearDef_166 D l sp
  obtain ⟨M', hM⟩ : ∃ M', M' = M * ((X + 2) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have MatrixLinearNs328 : 0 < M' := hM ▸ by positivity
  have M2 : M ∣ M' := ⟨_, hM⟩
  obtain ⟨r, z, core_arithmetic_eq_of_matrix_lem_184, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_eq_of_mvpoly_poly_lem (D := D) poly_prop_of_coeff_lem_4 ((Set.sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_lem_2534 : D.submoduleAbsDef ⊤ D.y₀ = D.X) ▸
    (core_arithmetic_le_lem_6338 D ⊤ _ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩).2.2.2.2.2.2.2.1) MatrixLinearNs328 (LinearRecurrenceNs110.trans M2) k
  choose A hA using fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) i => matrix_linear_ne_zero_lem_38 _ (((P.core_arithmetic_eq_lem_1398 combinatoricsGraphDef_36 matrix_linear_le_lem_368 card_abs_eq_lem_4 D).2.2 γ k _ (combinatorics_graph_le_lem_676 γ.2)).2.1 _ (matrix_linear_mem_lem_1776 i))
  have ideal_zmod_eventually_lem := fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) y (m : y ∈ D.X) => pow_ne_zero k (schemesCurvesDef_654 combinatoricsGraphDef_36 (combinatorics_graph_le_lem_676 γ.2) m).1
  replace hA : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, z (arithmeticAction γ.1 y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • of (A γ) *ᵥ z y := fun γ y m => funext fun i =>
    ((div_eq_iff (ideal_zmod_eventually_lem γ y m)).1 (hA γ i y m)).trans (mul_comm _ _)
  have un : ∀ (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (B : CoreArithmeticNs1920 r ℂ), (∀ y ∈ D.X, z (arithmeticAction γ.1 y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k • B *ᵥ z y) → of (A γ) = B :=
    fun γ B h => Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 core_arithmetic_eq_of_matrix_lem_184 _ _ (funext fun y => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact congrFun (smul_right_injective _ (ideal_zmod_eventually_lem γ y.1 y.2) ((hA γ y.1 y.2).symm.trans (h y.1 y.2))) i)
  have u1 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1 ∈ D.core_arithmetic_eq_of_matrix_lem_476 M' → of (A γ) = 1 := fun γ a => un γ 1 fun y m => by
    rw [one_mulVec]
    exact funext fun i => (matrix_linear_mem_lem_1776 i).2 γ a y m
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.core_arithmetic_eq_of_matrix_lem_476 3 →* (CoreArithmeticNs1920 r ℂ)ˣ, ∀ γ, (ψ γ).1 = of (A γ) := ⟨MonoidHom.toHomUnits ⟨⟨fun γ => of (A γ), u1 1 (one_mem _)⟩,
    fun γ δ => un _ _ fun y m => by
      rw [Subgroup.coe_mul, ← Y.core_arithmetic_eq_lem_6568, hA γ _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 δ.2) m), hA δ y m, B.abs_eq_lem_82, (schemesCurvesDef_654 combinatoricsGraphDef_36 (combinatorics_graph_le_lem_676 δ.2) m).2.1, mul_pow,
        mulVec_smul, smul_smul, mulVec_mulVec]⟩, fun _ => rfl⟩
  have : NeZero M' := ⟨MatrixLinearNs328.ne'⟩
  have v2 := Subgroup.index_dvd_of_le (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M'))).comp (D.core_arithmetic_eq_of_matrix_lem_476 3).subtype).ker)
    (K := ψ.ker) fun γ a => Units.ext ((hψ γ).trans (u1 γ (Subgroup.subset_closure ⟨combinatorics_graph_le_lem_676 γ.2, fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((Matrix.map_one _ Int.cast_zero Int.cast_one).trans
        (congrArg Units.val a).symm) i) j)⟩)))
  rw [Subgroup.index_ker, Subgroup.index_ker] at v2
  have := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' v2)
  have := Fintype.ofFinite ψ.range
  replace v2 := Nat.card_eq_fintype_card.ge.trans ((Nat.le_of_dvd Nat.card_pos v2).trans ((Nat.card_le_card_of_injective
    (β := Fin D.n → Fin D.n → ZMod M') (fun g => g.1.1) fun _ _ h => Subtype.ext (Units.ext h)).trans_eq
      (show _ = M' ^ D.n ^ 2 by simp [← pow_mul, sq])))
  obtain ⟨s, C₃, matrix_linear_eq_lem_8260⟩ := matrix_linear_eq_lem_8260 r ψ.range (fun g => g.1.1) fun g => ((isUnit_iff_isUnit_det _).1 g.1.isUnit).ne_zero
  refine ⟨Fintype.card ψ.range * k, _, by positivity, ?_, fun y i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y,
    fun i => witt_subspace_eq_lem_1516 ⟨?_, fun δ a y m => ?_⟩ LinearRecurrenceNs110, fun j f hf => ?_⟩
  · rw [pow_add, pow_mul, pow_add, pow_one, pow_mul]
    refine Nat.mul_le_mul (v2.trans ((Nat.pow_le_pow_right MatrixLinearNs328 (Nat.pow_le_pow_left l 2)).trans (Nat.pow_le_pow_left ?_ _)))
      (k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k))
    rw [hM]
    gcongr <;> omega
  · simp only [dotProduct_mulVec]
    exact (sum_prod_mem_lem_230 _ fun g _ => sum_mem_lem_544 _ fun i _ => sum_mem_lem_1720 _ (matrix_linear_mem_lem_1776 i)).1
  · simp only [hA ⟨δ, a⟩ y m, mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, mulVec_mulVec, ← hψ]
    rw [← pow_mul, mul_comm k]
    exact congrArg _ (Equiv.prod_comp (.mulRight ⟨_, ⟨δ, a⟩, rfl⟩) fun g : ψ.range => (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y)
  have IsCoreArithmeticLtPred24 : ∀ v : IsPolynomialRingsEqPred490 r ℂ, ∃ C : ℝ, ∀ b : IsPolynomialRingsEqPred490 r ℂ, (∀ u ∈ D.X, ‖b ⬝ᵥ z u‖ ≤ ∑ T ∈ 𝒯, |Φ T u|) → ‖b ⬝ᵥ v‖ ≤ C := fun v => by
    induction (span_flip_eq_top_iff_linearIndependent.2 core_arithmetic_eq_of_matrix_lem_184).ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ a => exact a.elim fun u e => e ▸ ⟨_, fun b h => h u.1 u.2⟩
    | zero => exact ⟨0, fun b _ => by simp⟩
    | add _ _ _ _ a a' => exact a.elim fun _ a => a'.elim fun _ a' => ⟨_, fun b h =>
        dotProduct_add b _ _ ▸ norm_add_le_of_le (a b h) (a' b h)⟩
    | smul c _ _ a => exact a.elim fun C a => ⟨‖c‖ * C, fun b h => by
        rw [dotProduct_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (a b h) (norm_nonneg _)⟩
  choose C₁ IsCoreArithmeticLtPred24 using IsCoreArithmeticLtPred24
  choose C₂ up using fun T => up D T M _ f M0 hf
  refine ⟨(∑ T ∈ 𝒯, |C₂ T|) * ((2 * ∑ i, |C₁ (Pi.single i 1)|) ^ Fintype.card ψ.range * (|C₃| * s.card)) ^ j, fun y m => ?_⟩
  obtain ⟨T, tm, -, t1, x, h, S⟩ := core_arithmetic_eq_lem_4108 y m
  obtain ⟨E, CoreArithmeticNs3744, E2, PolynomialRingsNs606⟩ := matrixLinearDef_166 T M' y x h S (LinearRecurrenceNs110.trans M2) (hM ▸ (Nat.pow_le_pow_left t1 _).trans (Nat.le_mul_of_pos_left _ M0))
  obtain ⟨b, hb⟩ := matrix_linear_ne_zero_lem_38 E CoreArithmeticNs3744
  have abelianHeightsDef_526 : 0 ≤ CoreArithmeticNs3740.rho D y x := div_nonneg (mul_pos (combinatorics_graph_le_lem_2564 m) (combinatorics_graph_le_lem_2564 S.pt.2.1.1)).le (sq_nonneg _)
  have norm_sum_eq_lem_28 : ∀ k f, norm_integral_eq_of_measurable_lem D k f y * √(CoreArithmeticNs3740.rho D y x ^ k) = ‖f y‖ * √(matrixMatrixDef_4 D y * CoreArithmeticNs3740.rho D y x) ^ k := fun k f => by
    have := (combinatorics_graph_le_lem_2564 m).le
    rw [norm_integral_eq_of_measurable_lem, mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
  have linear_recurrence_eq_lem_486 := (up T y x h S).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun T => |C₂ T|) (fun _ _ => abs_nonneg _) tm))
  have linear_recurrence_eq_lem_500 : ‖E y‖ ≤ (∑ i, |C₁ (Pi.single i 1)|) * ‖z y‖ := by
    rw [hb y m, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (le_trans ?_ (le_abs_self _)) (norm_le_pi_norm _ i)
    exact dotProduct_single_one b i ▸ IsCoreArithmeticLtPred24 _ b fun u a => hb u a ▸ (PolynomialRingsNs606 u a).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun T => |Φ T u|) (fun _ _ => abs_nonneg _) tm))
  have linear_recurrence_eq_lem_320 := (matrix_linear_eq_lem_8260 (z y)).trans (mul_le_mul (le_abs_self _) (s.sum_le_card_nsmul _
    ‖fun i => ∏ g : ψ.range, (s.equivFin.symm i).1 ⬝ᵥ g.1.1 *ᵥ z y‖ fun b a => (norm_le_pi_norm _ (s.equivFin ⟨b, a⟩)).trans_eq' (by
      simp only [Equiv.symm_apply_apply])) (by positivity) (abs_nonneg _))
  rw [norm_sum_eq_lem_28] at linear_recurrence_eq_lem_486 E2
  replace E2 := one_le_pow₀ (n := Fintype.card ψ.range * j) (E2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (by positivity)) zero_le_two))
  rw [mul_assoc, ← mul_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul linear_recurrence_eq_lem_486 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 (by positivity)) j) (by positivity)
    (by positivity))
  exact (le_mul_of_one_le_right (norm_nonneg _) E2).trans_eq (by ring)

end PureShimura.CombinatoricsGraphNs1064.G.I
