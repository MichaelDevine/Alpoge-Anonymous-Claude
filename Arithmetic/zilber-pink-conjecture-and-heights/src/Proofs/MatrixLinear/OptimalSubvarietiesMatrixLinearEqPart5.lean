import Proofs.MatrixLinear.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem matrix_linear_eq_lem_354 (hR : IsFinrankSubmoduleAbsLePred) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    artinGaloisDef_56 F.AlgebraicNumbers (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have sumDef_200 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.AlgebraicNumbers _ _ sumDef_200 sumDef_200).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have core_arithmetic_le_lem_4728 : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨core_arithmetic_le_lem_4728, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.AlgebraicNumbers κ := h.algebraicClosure
    simpa using this

theorem matrix_linear_eq_lem_12486 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) : ArtinGaloisStruct224 := by
  intro g
  refine ConvexMeasureNs412.mono (b.val_fld_284 g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n h_step_hyp_2372 D' κ hu linear_recurrence_eq_lem_486 K w linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 hw
  choose ρ hρ using abs_eq_lem_238 (r := r) (n := n)
  choose ι h_step_hyp_53702 ι2 using core_arithmetic_eq_of_zmod_lem_216 (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : complexAnalyticDef_96 (r + n)),
      ∏ j, ex ((suppCoeffDef o (Fin.natAdd r j) : ℂ) * (w k j * suppCoeffDef o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases abs_eq_zero_lem_122 o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have IsMatrixLinearLePred76 : ∀ T ∈ absDef_574 g r, ∀ w : Fin n → ℂ, IsCoreArithmeticEqPred10 T w ∈ absDef_574 g (r + n) := fun T hT w =>
    (matrix_linear_mem_lem_2696 l (matrix_linear_mem_lem_686 l (convex_measure_eq_zero_lem_18 r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K linear_recurrence_eq_lem_844 k i.1, fun T hT => ⟨IsMatrixLinearLePred76 T hT _, fun i =>
    prod_eq_lem_494 l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → MatrixLinearNs1734 (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have IsConvexMeasureEqPred148 : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (E j)) := fun w => by
    ext a a'
    simp only [E, matrixMatrixDef_14, submoduleMatrixMatrixDef_2, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(abelian_heights_ne_lem_18 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have artinGaloisDef_1418 : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have artinGaloisDef_678 : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ convex_measure_eq_zero_lem_18 r n * S * (convex_measure_eq_zero_lem_18 r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ convex_measure_eq_zero_lem_18 r n * S * (convex_measure_eq_zero_lem_18 r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [deriv_eq_lem_450 (matrix_linear_eq_lem_12964 n)]; ext a a'; simp [E, single_apply, (abelian_heights_ne_lem_18 _ _).symm]
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := matrix_linear_mem_lem_686 l (convex_measure_eq_zero_lem_18 r n) hT
  have PolynomialRingsNs498 := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := IsMatrixLinearLePred76 T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.val_fld_5832 g r M c 𝒯 hg).off T hT).2 none
    have sumDef_200 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have h_mem_hyp_3528 : ∀ j, κ j ∈ polynomialRingsDef_528 F.AlgebraicNumbers (D'.θ (IsCoreArithmeticEqPred10 T (w k'))) := fun j => by
      let o : complexAnalyticDef_96 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, suppCoeffDef o (Fin.castAdd n i) = suppCoeffDef none i := fun i => by simp [o, suppCoeffDef, abelian_heights_ne_lem_18]
      have := matrix_linear_mem_lem_1982 D' F.AlgebraicNumbers hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n), matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]
          simp only [v1]; rfl⟩
      simp only [mvpolyPolySumDef_62, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [prod_eq_lem_494 l b.hB1 hT _ v1, prod_eq_lem_494 l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, suppCoeffDef, h, ex]) (by simp)] at this
      have e1 : suppCoeffDef o (Fin.natAdd r j) = 1 := by simp [o, suppCoeffDef]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [suppCoeffDef, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have prodDef_40 : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : polynomialRingsDef_528 F.AlgebraicNumbers (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have h_ne_zero_hyp_520 : ∀ j, κ j ∈ K₀ := fun j => by
      have := matrix_linear_mem_lem_1694 F.AlgebraicNumbers (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have matrix_linear_mem_lem_1976 : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (artin_galois_le_lem_1376 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact prodDef_40 K linear_recurrence_eq_lem_844 _ _))
    have r1 := (k.hRK _ _ F.AlgebraicNumbers _ _ sumDef_200 (D'.matrix_linear_ne_zero_of_matrix_lem_2 hX)).2.1
    have r2 := (k.hRK _ _ F.AlgebraicNumbers _ _ (D'.matrix_linear_ne_zero_of_matrix_lem_2 hX) sumDef_200).2.2.1.1 fun o o' => artin_galois_prop_lem_440 (prodDef_40 _ h_mem_hyp_3528 _ _)
    have matrix_linear_le_lem_238 : artinGaloisDef_56 K₀ (D.θ T) ≤ artinGaloisDef_56 K₀ (D'.θ (IsCoreArithmeticEqPred10 T (w k'))) := artin_galois_le_lem_2340 k.hRK (D'.matrix_linear_ne_zero_of_matrix_lem_2 hX) (D.matrix_linear_ne_zero_of_matrix_lem_2 hT) fun i i' => by
      have := matrix_linear_mem_lem_1982 D' K₀ hX (matrix_linear_prop_lem_688 (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]; simp only [h_step_hyp_53702]⟩) (D.hom i' i))
      have e : ∀ x : tensorLiouvilleDef_74 g r M, co M (IsCoreArithmeticEqPred10 T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [prod_eq_lem_494 l b.hB1 hT _ (h_step_hyp_53702 x.1)]; simp [ι2, ex]
      simp only [matrix_linear_eq_lem_9498, e] at this
      exact artin_galois_prop_lem_440 this
    have matrix_linear_le_lem_1950 : artinGaloisDef_56 K₀ (D'.θ (IsCoreArithmeticEqPred10 T (w k'))) ≤ artinGaloisDef_56 K₀ (D.θ T) := artin_galois_le_lem_2340 k.hRK (D.matrix_linear_ne_zero_of_matrix_lem_2 hT) (D'.matrix_linear_ne_zero_of_matrix_lem_2 hX) fun i i' => by
      have := matrix_linear_mem_lem_1982 D K₀ hT (matrix_linear_prop_lem_688 (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_eq_lem_12964 n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (IsCoreArithmeticEqPred10 T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => prod_eq_lem_494 l b.hB1 hT _ (hρ x.1) x.2
      have schemesCurvesDef_850 : ∀ β, mvpolyPolySumDef_62 (fun x : tensorLiouvilleDef_74 g (r + n) M => ∏ j, ex ((suppCoeffDef x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * suppCoeffDef x.1 (Fin.natAdd r j)) / 2)) β ∈ polynomialRingsDef_528 K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ polynomialRingsDef_528 K₀ _) (tm K₀ h_ne_zero_hyp_520 k' x.1)) _
      simp only [matrix_linear_eq_lem_9498] at this
      refine artin_galois_prop_lem_440 ?_
      change mvpolyPolySumDef_62 _ _ / mvpolyPolySumDef_62 _ _ ∈ _
      rw [e, prod_eq_lem_376, prod_eq_lem_376, mul_div_mul_comm]
      exact mul_mem this (div_mem (schemesCurvesDef_850 _) (schemesCurvesDef_850 _))
    have val_fld_864 := ((k.hRK _ _ K₀ _ _ (D.matrix_linear_ne_zero_of_matrix_lem_2 hT) (D.matrix_linear_ne_zero_of_matrix_lem_2 hT)).2.2.2 K matrix_linear_mem_lem_1976).2 fun t ht =>
      artin_galois_le_lem_2018 (Subfield.closure_le.2 (Set.range_subset_iff.2 h_ne_zero_hyp_520)) (linear_recurrence_eq_lem_372 t ht)
    have prop_fld_2136 : D'.mvpolyPolyIdealDef_142 (IsCoreArithmeticEqPred10 T (w k')) = artinGaloisDef_56 F.AlgebraicNumbers (D'.θ (IsCoreArithmeticEqPred10 T (w k'))) :=
      (((b.val_fld_6416 g (r + n) M c 𝒯 hg h_step_hyp_2372 D').2.1 F.AlgebraicNumbers).2.2 _ hX).2.2.1 inferInstance
    rw [matrix_linear_eq_lem_354 k.hRK linear_recurrence_eq_lem_486, hK₀] at r1
    omega
  · obtain ⟨-, witt_subspace_eq_lem_336, -, -, core_arithmetic_exists_lem_182⟩ := (l.val_fld_5060 g r (r + n) (convex_measure_eq_zero_lem_18 r n)).1 T hT
    obtain ⟨matrix_linear_ne_zero_lem_334, -, core_arithmetic_exists_lem_1208⟩ := core_arithmetic_exists_lem_182 _ (PolynomialRingsNs498.matrix_linear_prop_lem_2132 l)
    have polynomial_rings_eq_lem_2634 := core_arithmetic_exists_lem_1208 ⊥ ((combinatorics_graph_le_of_card_lem bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ((l.val_fld_3830 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (artinGaloisDef_678 S hS).1
    obtain ⟨s1, s2⟩ := ((l.val_fld_546 g (r + n) _ _ u1).2.2.2.1 _ matrix_linear_ne_zero_lem_334).2.2.2.2 fun A hA => artin_galois_le_lem_684 l _ (matrix_linear_ne_zero_lem_334.2.1 A hA)
    have WittSubspaceNs1172 : ConvexMeasureNs1540 (subsetEqualIndicator g (Submodule.span ℚ (Set.range E)) ⊔ mvpoly_poly_coeff_ne_zero_lem (convex_measure_eq_zero_lem_18 r n) (tensorLiouvilleDef_70 𝔲 T)) (pull (convex_measure_eq_zero_lem_18 r n) T) :=
      ((l.val_fld_3830 g (r + n)).2.2 _ p1).1.up (witt_subspace_eq_lem_336.le.trans ((matrix_linear_le_lem_2196 _ le_sup_left).trans le_sup_right)) s1.2.1
    have SchemesCurvesNs650 : ConvexMeasureNs1540 _ (IsCoreArithmeticEqPred10 T (w k')) := WittSubspaceNs1172.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_left _ (by
      rw [wittMvpolyPolyDef_84]
      refine ⟨_, ?_, rfl⟩
      rw [IsConvexMeasureEqPred148]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]⟩)))
    have m1 := finrank_submodule_le_lem_6 (sup_le (SchemesCurvesNs650.matrix_linear_le_lem_1848 l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.val_fld_388 g (r + n)).2.2.1 h_step_hyp_2372 A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ tensorLiouvilleDef_70 𝔲 T)
        (((l.val_fld_388 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          tensorLiouvilleDef_70 h_step_hyp_2372 (IsCoreArithmeticEqPred10 T (w k')) ≤ _) (IsCoreArithmeticEqPred10 T (w k'))
    have log_sum_prod_exists_lem := WittSubspaceNs1172.submodule_mem_lem_382 l SchemesCurvesNs650
    rw [core_arithmetic_eq_lem_20322, artinGaloisDef_1418] at s2
    exact m1.trans (log_sum_prod_exists_lem.le.trans (by omega))
  · obtain ⟨k', hk⟩ := convexMeasureDef_208 G l p1 D'.symm E (matrix_linear_eq_of_lin_indep_lem_20 linear_recurrence_eq_lem_486 hw) fun k => by rw [← IsConvexMeasureEqPred148]; exact isSymm_diagonal _
    rw [← IsConvexMeasureEqPred148] at hk
    have hX := IsMatrixLinearLePred76 T hT (w k')
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_mem_lem_2696 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (convex_measure_eq_zero_lem_18 r n)ᵀ (IsCoreArithmeticEqPred10 T (w k')) = T := by
      have e1 : submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n)ᵀ = (submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n))ᵀ := rfl
      have e2 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n))ᵀ = (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n)))ᵀ := rfl
      have matrix_linear_eq_lem_9940 : (diagonal (Fin.addCases (fun _ => 0) (w k')) : ArtinGaloisNs1088 (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, IsCoreArithmeticEqPred10, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, e1, e2, transpose_transpose, Matrix.mul_assoc (polynomial_rings_eq_lem_2610 T), matrix_linear_eq_lem_9288 (matrix_linear_lt_lem_122 n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, matrix_eq_lem_634 (matrix_linear_ne_lem_120 n), deriv_eq_lem_450 (matrix_linear_ne_lem_120 n), matrix_linear_eq_lem_9940, add_zero]
      exact ((l.val_fld_1226 g r).1 T hT).1
    obtain ⟨-, witt_subspace_eq_lem_336, -, -, core_arithmetic_exists_lem_182⟩ := (l.val_fld_5060 g (r + n) r (convex_measure_eq_zero_lem_18 r n)ᵀ).1 _ hX
    have core_arithmetic_exists_lem_1208 := (core_arithmetic_exists_lem_182 _ ((((l.val_fld_3830 g (r + n)).2.2 _ hX).2.2.2.2.2 h_step_hyp_2372 D'.symm).1.matrix_linear_prop_lem_2132 l)).2.2 _ hk fun S hS => (artinGaloisDef_678 S hS).2
    rw [back] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_1208
    have m1 := finrank_submodule_le_lem_6 (sup_le (witt_subspace_eq_lem_336.le.trans (matrix_linear_le_lem_2196 _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ tensorLiouvilleDef_70 h_step_hyp_2372 _)
        (((l.val_fld_388 g (r + n)).2.2.1 h_step_hyp_2372 _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, matrix_eq_lem_634 (matrix_linear_eq_lem_12964 n)]⟩) :
          tensorLiouvilleDef_70 𝔲 T ≤ mvpoly_poly_coeff_ne_zero_lem (convex_measure_eq_zero_lem_18 r n)ᵀ (tensorLiouvilleDef_70 h_step_hyp_2372 (IsCoreArithmeticEqPred10 T (w k')))) T
    rw [artinGaloisDef_1418] at core_arithmetic_exists_lem_1208
    exact ⟨k', (Nat.add_le_add_right m1 n).trans core_arithmetic_exists_lem_1208⟩
end OptimalSubvarieties
