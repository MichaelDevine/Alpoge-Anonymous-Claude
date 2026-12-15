import Proofs.CoreArithmetic.DCoreArithmeticStruct84
import Proofs.MatrixLinear.MatrixLinearNs2850CoreArithmeticEq

noncomputable section

open NumberField Height Real Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm.WittSubspaceNs250 Arithmetic2 ProjectiveVarieties.B

namespace ProjectiveVarieties.D

open MatrixLinearNs2850 in
theorem artin_galois_eq_lem_5500 : CoreArithmeticNs14 → WittSubspaceNs904.Frames2 → MvpolyPolyFinPlaceStruct6 → IsMatrixDetExistsPred66 → IsPolynomialRingsEqPred1536 := by
  intro o integralDef_28 _ linear_recurrence_eq_zero_of_submodule_matrix_lem_4 E ι _ _ _ s p m x ψ τ f top ind linear_recurrence_eq_lem_96 fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := core_arithmetic_prop_lem_12 τ
  obtain ⟨submoduleDef_184, d, δ, du, hd⟩ := ArtinGaloisStruct12 o.val_fld_4424 j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, MatrixLinearNs328, mvpoly_poly_le_of_submodule_lem, matrix_eq_zero_lem_168, h_le_hyp_13528, hb⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 E ι s p m x ψ _ f top ind linear_recurrence_eq_lem_96 fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((matrix_eq_zero_lem_168 a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => suppSumDef (fun b => δ b) (u a) ((matrix_eq_zero_lem_168 a).1.symm.trans_ne (matrix_eq_zero_lem_168 a).2.1)
  have on : ∀ a, j (mvpoly_poly_eq_lem t a) = mvpoly_poly_eq_lem (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have matrix_linear_le_lem_2040 : ∀ a, mvpoly_poly_eq_lem (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : AbcStatement.Pair :=
    { K := K, M := p, x := mvpoly_poly_eq_lem t, x_zero := rfl, x_ne := fun a e => matrix_linear_le_lem_2040 a (by rw [← on, e, map_zero]), adjoin_x := submoduleDef_184
      n := p, deriv_sum_eq_of_coeff_lem := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have h_step_hyp_43616 : ∀ a, j (P.matrixDetDef_90 (u₀ a)) = J a := fun a =>
    (matrix_linear_eq_lem_128 j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (matrix_eq_zero_lem_168 a).1.symm)
  obtain ⟨G, hG⟩ := integralDef_28 P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (matrix_eq_zero_lem_168 a).2.1 ((h_step_hyp_43616 a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, AbelianHeightsNs112 (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, convexMeasureDef_642, core_arithmetic_iff_lem_206, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := convexMeasureDef_48 (AbelianHeightsNs112 (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := mvpoly_poly_eq_lem (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) mvpoly_poly_le_of_submodule_lem (fun a => on a ▸ lo _) (fun a => h_step_hyp_43616 a ▸ lo _) (fun a i => hu a i ▸ lo _) h_le_hyp_13528
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), convexMeasureDef_642,
    fun F _ _ M B ev hr M0 IsValExistsPred50 ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (IsValExistsPred50 k) (IsValExistsPred50 (core_arithmetic_iff_lem_206 y k))
  have h_subset_hyp_70 : (T : Set E) ⊆ B := fun y k => IsValExistsPred50 (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := sum_le_lem_4 (m := m) (τ := fun a => ev (mvpoly_poly_eq_lem (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 MatrixLinearNs328 (n0 f witt_subspace_eq_lem_2272 linear_recurrence_eq_lem_96) (fun a => n0 _ (witt_subspace_eq_lem_3180 a) (matrix_linear_le_lem_2040 a)) (fun a => n0 _ (witt_subspace_le_lem_560 a) (matrix_eq_zero_lem_168 a).2.1)
    (fun a i => n0 _ (core_arithmetic_eq_lem_5898 a i) (u1 a i)) (fun w => (hb B F ev w.1 h_subset_hyp_70 ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 h_subset_hyp_70 ⟨φ, h⟩).2 w.add_le).1) fun w abelianHeightsDef_260 complexAnalyticDef_38 => by
      obtain ⟨B', matrix_linear_ne_zero_of_mvpoly_poly_lem_16, h', supp_coeff_eq_lem_16, complex_analytic_eq_lem_432, core_arithmetic_le_lem_1694, y2⟩ := good w abelianHeightsDef_260
      have q := ((hb B' F matrix_linear_ne_zero_of_mvpoly_poly_lem_16 w.1 (fun y k => (complex_analytic_eq_lem_432 y (s1 k)).1) h').2 w.add_le).2 supp_coeff_eq_lem_16 complexAnalyticDef_38 core_arithmetic_le_lem_1694 y2
      simp only [(complex_analytic_eq_lem_432 _ witt_subspace_eq_lem_2272).2, fun a => (complex_analytic_eq_lem_432 _ (witt_subspace_eq_lem_3180 a)).2, fun a => (complex_analytic_eq_lem_432 _ (witt_subspace_le_lem_560 a)).2, fun a i => (complex_analytic_eq_lem_432 _ (core_arithmetic_eq_lem_5898 a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := convexMeasureDef_606 h j
  let z : V.CoreArithmeticNs62 K F := ⟨A, χ⟩
  have artinGaloisDef_98 : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (IsValExistsPred50 k))).trans (hχ ⟨y, hA y (IsValExistsPred50 k)⟩)
  have main : V.infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (mvpoly_poly_eq_lem t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (IsValExistsPred50 (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => artinGaloisDef_98 _ (h_step_hyp_43616 β) (witt_subspace_le_lem_560 β), funext₂ fun β i => artinGaloisDef_98 _ (hu β i) (core_arithmetic_eq_lem_5898 β i), funext fun i => artinGaloisDef_98 _ (on i) (witt_subspace_eq_lem_3180 i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.infPlaceFinPlaceDef_4 (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.infPlaceFinPlaceDef_4, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have matrix_linear_le_lem_238 : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, matrix_linear_le_lem_238, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ fin_place_ne_zero_lem_16 w
      · exact e.ge
  exact (artinGaloisDef_50 (τ := fun a => ev (mvpoly_poly_eq_lem (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (MatrixLinearNs2850.abelian_heights_le_lem_14 k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (IsSumLtPred F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end ProjectiveVarieties.D
