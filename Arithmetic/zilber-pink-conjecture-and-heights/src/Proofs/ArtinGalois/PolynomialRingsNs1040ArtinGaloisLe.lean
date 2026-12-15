import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.PolynomialRingsNs1040ConvexMeasure34
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CombinatoricsGraph.KMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876.PolynomialRingsNs1040
open PureShimura Matrix PureShimuraBounds.K PureShimuraBounds.ArtinGaloisNs2270 IntermediateField
open Z.PolynomialRingsNs1040 (IsConvexMeasureExistsPred2 suppCoeffSumDef_2 submoduleAbsDef_2 card_abs_prod_le_lem convexMeasureDef_34)
open Module (finrank)
theorem artin_galois_le_lem_1074 : FinrankCardAbsStruct := fun κ κ' _ _ R G p q k η B n n' g h c s => core_arithmetic_le_lem_2860 (j := 1) (k := 2) ▸ CoreArithmeticNs186.affineHeight κ κ' _ p q k η (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (IsIdealAbsExistsPred n) (IsIdealAbsExistsPred n') s
  ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 (κ → ℂ) (κ' → ℂ) R B (by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using n) (by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using n') _ g () p q h).2 c).1
theorem convex_measure_eq_zero_lem_18 {R r r' : ℕ} (B : ContainsSpecialLinear R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : IsArtinGaloisEqPred1512 R G) (j) :
    IsArtinGaloisEqPred1512 (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨h⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r' 0 := ⟨h'⟩
  have := CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) g
  exact polynomial_rings_prop_of_abs_lem_6 B
theorem card_eq_lem_558 : FinrankMatrixCardStruct := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, matrix_linear_le_lem_842, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  have mvpoly_poly_tot_deg_le_lem_236 : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, polynomial_rings_eq_lem_4406, h1, t, t0, polynomial_rings_exists_lem_690⟩ := artin_galois_le_lem_1074 _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (IsIdealAbsExistsPred (by simpa)) (IsIdealAbsExistsPred (by simpa)) (convex_measure_eq_zero_lem_18 B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y + z) i /
      C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, matrix_linear_eq_lem_4104, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (IsConvexMeasureExistsPred2 ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (submoduleAbsDef_2 ⟨b, matrix_linear_eq_lem_4104, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [core_arithmetic_le_lem_2860] at polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  replace polynomial_rings_exists_lem_690 := fun i => (mul_assoc t (C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) j)⁻¹ (C'.θ 3 (submoduleMatrixMatrixDef_2 α *ᵥ y + z) i)).symm ▸ polynomial_rings_exists_lem_690 (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (core_arithmetic_le_lem_90 B le_rfl (IsIdealAbsExistsPred mvpoly_poly_tot_deg_le_lem_236)))))), ⟨mem y hy, polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986 (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(polynomial_rings_exists_lem_690 i).1, (polynomial_rings_exists_lem_690 i).2.1, fun σ => ((polynomial_rings_exists_lem_690 i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_5182 (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (polynomial_rings_exists_lem_690 i).1 (polynomial_rings_exists_lem_690 l).1
theorem artin_galois_eq_lem_7718 (polyIdealPrimeDef : CardStruct106) : IsCoreArithmeticLePred410 := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((polyIdealPrimeDef Unit _ (A 1 R) (fun u => ∃ v, IsPolynomialRingsExistsPred280 D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (k := 0)) (IsIdealAbsExistsPred (by simpa)) (by
    generalize IsPolynomialRingsExistsPred280 D.X (C.θ 3) (C.θ 3) = G at g
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (C.r 3) 0 := ⟨r⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) g).comp
    exact polynomial_rings_prop_of_abs_lem_6 B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, IsPolynomialRingsExistsPred280 D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | PolynomialRingsNs8 (A 9 (A 1 R)) f}, fun P h => PolynomialRingsNs274.polynomial_rings_eq_lem_1320 h.2 (core_arithmetic_le_lem_2860.trans_le (core_arithmetic_le_lem_5182 (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, MatrixLinearNs826.K.polynomial_rings_eq_of_mvpoly_poly_lem_856 a, b x m, mul_zero])
    exact ⟨x, m, submoduleAbsDef_2 q e⟩
  · obtain ⟨s, s0, q⟩ := suppCoeffSumDef_2 n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end PureShimuraBounds.MatrixLinearNs1876.PolynomialRingsNs1040
