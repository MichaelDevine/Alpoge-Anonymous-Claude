import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.AbelianHeights.PolynomialRingsNs188AbsAbelianHeightsEq
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.PolynomialRings.GPolynomialRingsNs612
import Proofs.PolynomialRings.PolynomialRingsNs188SuppCoeffSum
import Proofs.MatrixLinear.EMatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs188NumPolynomialRingsLe
import Proofs.AbelianHeights.PolynomialRingsNs188PolynomialRingsLe
import Proofs.PolynomialRings.PolynomialRingsNs236SumEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs188

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

theorem polynomial_rings_prop_of_card_abs_lem_10 (δ z D1 T' : ℕ) (hδ : 1024 ≤ δ) (h_le_hyp_8876 : z ≤ 10) (h_le_hyp_10062 : D1 ≤ δ ^ 673) (hD1 : 1 ≤ D1)
    (h_le_hyp_14878 : T' ≤ δ ^ 673) (core_arithmetic_eq_lem_9840 w : Fin 10) (c1 c2 : Fin 10 → ℕ) (hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1)
    (norm_le_lem_26 : ∀ i, c2 i ≤ δ ^ 62 + 1) (v : (Fin z → Fin D1) → ℤ)
    (hvb : ∀ ι, |v ι| ≤ 2 ^ ((Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10) *
      (2 * δ ^ 1534 + (Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10)))) :
    CoreArithmeticNs2664 (bind₁ (IsMvpolyPolyLtPred6 w c1) (bind₁ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2) (∑ ι, v ι • monomial (polynomial_rings_exists_lem_34 z D1 ι) (1 : ℤ))))
      (ConvexMeasureNs86 δ) := by
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  set h_step_hyp_22654 : MvpolyPolyStruct20 := ∑ ι, v ι • monomial (polynomial_rings_exists_lem_34 z D1 ι) (1 : ℤ) with h_has_sum_hyp_2
  have hD0 : 10 * D1 ≤ δ ^ 674 := by
    calc 10 * D1 ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_le_hyp_10062
      _ = δ ^ 674 := by rw [← pow_succ']
  have h_nat_deg_hyp_76 : h_step_hyp_22654.totalDegree ≤ δ ^ 674 := (tot_deg_sum_le_lem z D1 v).trans hD0
  have h_eq_hyp_2988 : D1 ^ z ≤ δ ^ 6730 :=
    calc D1 ^ z ≤ D1 ^ 10 := Nat.pow_le_pow_right hD1 h_le_hyp_8876
      _ ≤ (δ ^ 673) ^ 10 := Nat.pow_le_pow_left h_le_hyp_10062 10
      _ = δ ^ 6730 := by rw [← pow_mul]
  have h_le_hyp_1094 : Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8045 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h_le_hyp_13938 : δ ^ 63 * T' ≤ δ ^ 736 := by
      calc _ ≤ δ ^ 63 * δ ^ 673 := Nat.mul_le_mul le_rfl h_le_hyp_14878
        _ = δ ^ 736 := by rw [← pow_add]
    have matrix_linear_eq_lem_12938 : 10 * D1 + δ ^ 63 * T' + 1 ≤ δ ^ 737 := by
      have a1 : δ ^ 674 ≤ δ ^ 736 := Nat.pow_le_pow_right h1 (by norm_num)
      have a2 : 1 ≤ δ ^ 736 := Nat.one_le_pow _ _ (by omega)
      have a3 : 3 * δ ^ 736 ≤ δ ^ 737 := by
        calc 3 * δ ^ 736 ≤ δ * δ ^ 736 := Nat.mul_le_mul_right _ (by omega)
          _ = δ ^ 737 := by rw [← pow_succ']
      omega
    have combinatoricsGraphDef_634 : 10 * T' ≤ δ ^ 674 := by
      calc 10 * T' ≤ δ * δ ^ 673 := Nat.mul_le_mul (by omega) h_le_hyp_14878
        _ = δ ^ 674 := by rw [← pow_succ']
    have combinatoricsGraphDef_290 : 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 ≤ δ ^ 8044 := by
      calc _ ≤ δ ^ 674 * (δ ^ 737) ^ 10 := Nat.mul_le_mul combinatoricsGraphDef_634 (Nat.pow_le_pow_left matrix_linear_eq_lem_12938 10)
        _ = δ ^ 8044 := by rw [← pow_mul, ← pow_add]
    exact (Nat.add_le_add h_eq_hyp_2988 combinatoricsGraphDef_290).trans (polynomial_rings_le_lem_908 h2 (by norm_num) (by norm_num))
  set h_card_eq_hyp_82 := Fintype.card (Fin z → Fin D1) + 10 * T' * (10 * D1 + δ ^ 63 * T' + 1) ^ 10 with h_step_hyp_39794
  have hE : h_card_eq_hyp_82 * (2 * δ ^ 1534 + h_card_eq_hyp_82) ≤ δ ^ 16091 := by
    have : 2 * δ ^ 1534 + h_card_eq_hyp_82 ≤ δ ^ 8046 := by
      have : 2 * δ ^ 1534 ≤ δ ^ 1535 := by
        calc 2 * δ ^ 1534 ≤ δ * δ ^ 1534 := Nat.mul_le_mul_right _ h2
          _ = δ ^ 1535 := by rw [← pow_succ']
      exact (Nat.add_le_add this h_le_hyp_1094).trans (polynomial_rings_le_lem_908 h2 (by norm_num) (by norm_num))
    calc _ ≤ δ ^ 8045 * δ ^ 8046 := Nat.mul_le_mul h_le_hyp_1094 this
      _ = δ ^ 16091 := by rw [← pow_add]
  have h_padic_val_finrank_le_hyp : ∀ ι, (v ι).natAbs ≤ 2 ^ δ ^ 16091 := fun ι => by
    have h4 : (2 : ℤ) ^ (h_card_eq_hyp_82 * (2 * δ ^ 1534 + h_card_eq_hyp_82)) ≤ 2 ^ δ ^ 16091 :=
      pow_le_pow_right₀ (by norm_num) hE
    have h5 := (hvb ι).trans h4
    rw [← Int.natCast_natAbs] at h5
    exact_mod_cast h5
  have h_le_hyp_13940 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (polynomial_rings_le_lem_908 h2 (by norm_num) (by norm_num))
  have h_norm_lt_hyp_10 : δ ^ 14 + 1 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 14 + 1 + 1 ≤ δ ^ 14 + δ ^ 14 by omega).trans (polynomial_rings_le_lem_908 h2 (by norm_num) (by norm_num))
  have val_fld_1424 : mvpolyPolySuppDef_6 h_step_hyp_22654 ≤ 2 ^ δ ^ 16092 :=
    (sum_le_lem_1368 z D1 v _ h_padic_val_finrank_le_hyp).trans (polynomial_rings_le_lem_4 h2 (polynomial_rings_le_lem_1818 h_eq_hyp_2988) le_rfl (by norm_num) (by norm_num))
  have val_fld_2760 : mvpolyPolySuppDef_6 (bind₁ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2) h_step_hyp_22654) ≤ 2 ^ δ ^ 16093 :=
    (tot_deg_le_lem_26 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 h_step_hyp_22654).trans (polynomial_rings_le_lem_4 h2 val_fld_1424 (polynomial_rings_le_lem_446 h1 (polynomial_rings_le_lem_1818 h_le_hyp_13940) h_nat_deg_hyp_76 (show 63 + 674 ≤ 737 by norm_num))
      (by norm_num) (by norm_num))
  have h_tot_deg_le_hyp_32 : (bind₁ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2) h_step_hyp_22654).totalDegree ≤ δ ^ 674 := by
    rw [tot_deg_le_lem_104 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26]; exact h_nat_deg_hyp_76
  refine ⟨?_, ?_⟩
  · rw [tot_deg_le_lem_104 w c1 _ hc1]
    refine h_tot_deg_le_hyp_32.trans ?_
    unfold ConvexMeasureNs86; exact Nat.pow_le_pow_right h1 (by norm_num)
  · refine (tot_deg_le_lem_26 w c1 _ hc1 _).trans ((polynomial_rings_le_lem_4 h2 val_fld_2760 (polynomial_rings_le_lem_446 h1 (polynomial_rings_le_lem_1818 h_norm_lt_hyp_10) h_tot_deg_le_hyp_32
      (show 15 + 674 ≤ 689 by norm_num)) (show 16093 < 16094 by norm_num) (by norm_num)).trans ?_)
    unfold ConvexMeasureNs86; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right h1 (by norm_num))

set_option maxHeartbeats 400000 in
theorem polynomial_rings_eq_lem_4714 : PolyCoeffNatDegStruct6 := by
  intro F _ _ y q z δ K ξ lam mu m hK h_le_hyp_11792 hS w hw c1 hc1 c N MatrixLinearNs2128 α β' hc val_fld_4070 h_tot_deg_le_hyp_6 h_step_hyp_28792 h_step_hyp_25710 h_eq_hyp_4996 h_mem_hyp_3346
    h_step_hyp_8196 h_eq_hyp_9166 h_eq_hyp_9566 h_eq_hyp_6626 h_le_hyp_7408 h_le_hyp_8284 hbv polynomial_rings_eq_lem_496 supp_coeff_le_of_mvpoly_poly_lem_80 h_eq_zero_hyp_124
  obtain ⟨h_le_hyp_8876, hLP, h_step_hyp_55526, h_eq_hyp_688, h_ne_zero_hyp_1726⟩ := hS
  have hδ : 1024 ≤ δ := hK.trans h_le_hyp_11792
  have hK1 : 1 ≤ K := by omega
  have h2 : 2 ≤ δ := by omega
  have h1 : 1 ≤ δ := by omega
  obtain ⟨h_le_hyp_14878, hsum, -, h_le_hyp_10062⟩ := core_arithmetic_le_lem_104 δ K hδ hK1 h_le_hyp_11792
  set b' := α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff with hb'
  have h_ne_zero_hyp_960 : b' ≠ 0 := by
    intro h; rw [h, totalDegree_zero] at polynomial_rings_eq_lem_496; exact lt_irrefl _ polynomial_rings_eq_lem_496
  have hz2 : 2 ≤ z := by
    by_contra hz
    have e : IsPolynomialRingsLtPred94 (z - 1) = ∅ := by ext i; simp [IsPolynomialRingsLtPred94]; omega
    rw [e, Finset.subset_empty] at hbv
    have e2 := (vars_eq_empty_iff_eq_C).1 hbv
    rw [e2, totalDegree_C] at polynomial_rings_eq_lem_496; exact lt_irrefl _ polynomial_rings_eq_lem_496
  set core_arithmetic_eq_lem_9840 : Fin 10 := ⟨z - 2, by omega⟩ with hj2
  have h_lt_hyp_1918 : core_arithmetic_eq_lem_9840 < w := by rw [Fin.lt_def]; simp only [core_arithmetic_eq_lem_9840]; omega
  have h_subset_hyp_228 : b'.vars ⊆ IsPolynomialRingsLePred core_arithmetic_eq_lem_9840 := hbv.trans (by
    intro i; simp only [IsPolynomialRingsLtPred94, IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, core_arithmetic_eq_lem_9840]; omega)
  obtain ⟨c2, h_le_hyp_1040, -, -, h_step_hyp_48640⟩ := mvpoly_poly_mem_lem_248 10 core_arithmetic_eq_lem_9840 b' h_ne_zero_hyp_960 h_subset_hyp_228 ℚ 1 0 (Or.inl one_ne_zero)
  have norm_le_lem_26 : ∀ i, c2 i ≤ δ ^ 62 + 1 := fun i => (h_le_hyp_1040 i).trans (by omega)
  set CoreArithmeticNs2740 : MvpolyPolyStruct20 →+* MvpolyPolyStruct20 := (bind₁ (wittSubspaceDef_454 core_arithmetic_eq_lem_9840 c2) : MvpolyPolyStruct20 →ₐ[ℤ] MvpolyPolyStruct20).toRingHom with hS2
  set D1 := δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 with hD1
  set T' := K * (10 * D1) with hT'
  set μ := polynomialRingsDef_702 δ with hμ
  set k := MatrixLinearNs2128.natDegree with hk'
  have hk : k ≤ δ ^ 43 := le_trans (Nat.le_add_left _ _) (h_eq_hyp_4996 k le_rfl)
  have h_step_hyp_48220 : ∀ n, (MatrixLinearNs2128.coeff n).totalDegree ≤ δ ^ 43 := fun n => by
    by_cases hn : n ≤ k
    · exact le_trans (Nat.le_add_right _ _) (h_eq_hyp_4996 n hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have h_le_hyp_9244 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => tot_deg_le_of_mvpoly_poly_lem_334 _ (hLP.1 i).1
  have hbd' : ∀ p : MvpolyPolyStruct20, (((bind₁ lam : MvpolyPolyStruct20 →ₐ[ℤ] MvpolyPolyStruct20) : MvpolyPolyStruct20 →+* MvpolyPolyStruct20) p).totalDegree ≤ p.totalDegree :=
    fun p => (supp_coeff_sum_mem_lem_48 _ _ p lam).2 h_le_hyp_9244
  have hX1 : ArtinGaloisJoinNs (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) 0 (2 * μ + 5) :=
    polynomial_rings_prop_of_poly_lem_4 (polynomial_rings_prop_of_poly_coeff_lem_6 (polynomial_rings_prop_of_poly_lem_16 (poly_coeff_lt_lem_4 2) (polynomial_rings_prop_of_poly_tot_deg_lem _ hbd' (tot_deg_eq_lem_28 μ (T' + μ) c)))
      (Polynomial.coeff_X_mul_zero _)) le_rfl (by omega)
  have h_step_hyp_61424 : ArtinGaloisJoinNs (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) (0 + 2 * (T' + μ)) 0 :=
    polynomial_rings_prop_of_poly_lem_16 (poly_coeff_lt_lem_4 0) (polynomial_rings_prop_of_poly_tot_deg_lem _ hbd' (tot_deg_eq_lem_32 μ (T' + μ) c))
  have h_eq_hyp_4796 : ArtinGaloisJoinNs N (δ ^ 14) 0 := fun n => by simpa using (h_step_hyp_28792 n).2.1
  have h_eq_hyp_4024 := nat_deg_prop_of_poly_coeff_lem lam μ T' c N MatrixLinearNs2128 α β' 0 (2 * μ + 5) (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    hX1 h_eq_hyp_9566 h_eq_hyp_6626 h_eq_hyp_4796 h_step_hyp_48220
  have h_eq_hyp_8934 := nat_deg_prop_of_poly_coeff_lem lam μ T' c N MatrixLinearNs2128 α β' (0 + 2 * (T' + μ)) 0 (δ ^ 62) (δ ^ 62) (δ ^ 14) (δ ^ 43)
    h_step_hyp_61424 h_eq_hyp_9566 h_eq_hyp_6626 h_eq_hyp_4796 h_step_hyp_48220
  have hT := polynomial_rings_le_lem_1844 δ T' hδ h_le_hyp_14878

  have h_step_hyp_46216 : δ * δ ^ 674 = δ ^ 675 := by rw [← pow_succ']
  have h_step_hyp_54848 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * (0 + 2 * (T' + μ)))) ≤ δ ^ 720 := by
    have e1 : k * (0 + 2 * (T' + μ)) ≤ δ ^ 718 := by
      calc _ ≤ δ ^ 43 * (δ * δ ^ 674) := Nat.mul_le_mul hk (by nlinarith)
        _ = δ ^ 718 := by rw [← pow_succ', ← pow_add]
    have a1 : δ ^ 62 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 14 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : δ ^ 43 ≤ δ ^ 718 := Nat.pow_le_pow_right h1 (by norm_num)
    have polynomial_rings_le_lem_1128 : 5 * δ ^ 718 ≤ δ ^ 720 := by
      have : δ ^ 720 = δ ^ 2 * δ ^ 718 := by rw [← pow_add]
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have h_step_hyp_22762 : ∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ (δ ^ 2) := fun i => (hLP.1 i).2
  have h_le_hyp_3060 := abelian_heights_prop_of_poly_coeff_lem δ T' c hδ h_le_hyp_14878 hc lam h_step_hyp_22762 N MatrixLinearNs2128 α β' h_tot_deg_le_hyp_6 (fun i => (h_step_hyp_28792 i).2.2) hk h_mem_hyp_3346 h_le_hyp_7408 h_le_hyp_8284
  have hN := abelian_heights_le_of_poly_coeff_lem δ hδ N h_tot_deg_le_hyp_6 (fun i => (h_step_hyp_28792 i).2.2)
  have h_le_hyp_13940 : δ ^ 62 + 1 + 1 ≤ δ ^ 63 := by
    have : 2 ≤ δ ^ 62 := h2.trans (Nat.le_self_pow (by norm_num) δ)
    exact (show δ ^ 62 + 1 + 1 ≤ δ ^ 62 + δ ^ 62 by omega).trans (polynomial_rings_le_lem_908 h2 (by norm_num) (by norm_num))
  have h_step_hyp_25704 : ∀ p : MvpolyPolyStruct20, (CoreArithmeticNs2740 p).totalDegree = p.totalDegree := fun p => witt_subspace_mem_lem_628 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 p
  have h_step_hyp_56506 : ∀ p : MvpolyPolyStruct20, mvpolyPolySuppDef_6 (CoreArithmeticNs2740 p) ≤ mvpolyPolySuppDef_6 p * (δ ^ 62 + 1 + 1) ^ p.totalDegree :=
    fun p => exp_eventually_lem_16 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 p
  have h_lt_hyp_1848 : ∀ j', core_arithmetic_eq_lem_9840 < j' → ∀ H : MvpolyPolyStruct20, CombinatoricsGraphNs888 j' H → CombinatoricsGraphNs888 j' (CoreArithmeticNs2740 H) :=
    fun j' h H hH => poly_eq_lem_190 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 j' h H hH
  set base : Fin 10 → Polynomial MvpolyPolyStruct20 := fun j =>
    if j = core_arithmetic_eq_lem_9840 then polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β' else if j = w then N else Polynomial.C (m j) with hbase
  set Rel : Fin 10 → Polynomial MvpolyPolyStruct20 := fun j => (base j).map CoreArithmeticNs2740 with core_arithmetic_eq_lem_21646
  have h_mem_hyp_3830 : ∀ j : Fin 10, z - 2 ≤ j.val → j = core_arithmetic_eq_lem_9840 ∨ j = w ∨ (z ≤ j.val ∧ j ≠ core_arithmetic_eq_lem_9840 ∧ j ≠ w) := by
    intro j hj
    by_cases a : j = core_arithmetic_eq_lem_9840
    · exact Or.inl a
    · by_cases b : j = w
      · exact Or.inr (Or.inl b)
      · refine Or.inr (Or.inr ⟨?_, a, b⟩)
        have a' : j.val ≠ z - 2 := fun h => a (Fin.ext h)
        have b' : j.val ≠ w.val := fun h => b (Fin.ext h)
        omega
  have hb2 : base core_arithmetic_eq_lem_9840 = polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β' := by simp [hbase]
  have hbw : base w = N := by simp [hbase, (ne_of_lt h_lt_hyp_1918).symm]
  have hbo : ∀ j, j ≠ core_arithmetic_eq_lem_9840 → j ≠ w → base j = Polynomial.C (m j) := fun j a b => by simp [hbase, a, b]
  have h_ne_zero_hyp_368 : ((((T' + μ).factorial ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  have h_step_hyp_14068 : (Rel core_arithmetic_eq_lem_9840).coeff 0 = C (((T' + μ).factorial ^ k : ℕ) : ℤ) * bind₁ (wittSubspaceDef_454 core_arithmetic_eq_lem_9840 c2) b' := by
    show (Polynomial.map CoreArithmeticNs2740 (base core_arithmetic_eq_lem_9840)).coeff 0 = _
    rw [Polynomial.coeff_map, hb2, coeff_nat_deg_eq_of_poly_lem, map_mul, hS2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_C_right, b', hk']

  have h_step_hyp_43882 : ∀ j : Fin 10, z - 2 ≤ j.val → CombinatoricsGraphNs888 j ((Rel j).coeff 0) := by
    intro j hj
    rcases h_mem_hyp_3830 j hj with h | h | ⟨h_step_hyp_16642, a, b⟩
    · rw [h, h_step_hyp_14068]; exact coeff_tot_deg_le_lem core_arithmetic_eq_lem_9840 _ h_ne_zero_hyp_368 _ ⟨h_step_hyp_48640, by rw [witt_subspace_mem_lem_628 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26]; exact polynomial_rings_eq_lem_496⟩
    · rw [h]; show CombinatoricsGraphNs888 w ((Polynomial.map CoreArithmeticNs2740 (base w)).coeff 0)
      rw [Polynomial.coeff_map, hbw]; exact h_lt_hyp_1848 w h_lt_hyp_1918 _ val_fld_4070
    · show CombinatoricsGraphNs888 j ((Polynomial.map CoreArithmeticNs2740 (base j)).coeff 0)
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero]
      exact h_lt_hyp_1848 j (by rw [Fin.lt_def]; simp only [core_arithmetic_eq_lem_9840]; omega) _ (h_eq_hyp_688 j h_step_hyp_16642).1
  have h_log_hyp_526 : δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0)) + (2 * μ + 5) ≤ δ ^ 63 := by
    have a1 : δ ^ 14 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a2 : δ ^ 43 ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have a3 : μ ≤ δ ^ 62 := Nat.pow_le_pow_right h1 (by norm_num)
    have polynomial_rings_le_lem_1128 : 5 ≤ δ ^ 62 := (show 5 ≤ δ by omega).trans (Nat.le_self_pow (by norm_num) δ)
    have polynomial_rings_le_lem_1056 : 7 * δ ^ 62 ≤ δ ^ 63 := by rw [pow_succ]; nlinarith
    simp only [mul_zero, add_zero]; omega
  have IsPolyCoeffNatDegLePred6 : ∀ j : Fin 10, z - 2 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ δ ^ 63 * i := by
    intro j hj i hi
    show ((Polynomial.map CoreArithmeticNs2740 (base j)).coeff i).totalDegree ≤ _
    rw [Polynomial.coeff_map]
    rcases h_mem_hyp_3830 j hj with h | h | ⟨h_step_hyp_16642, a, b⟩
    · rw [h, hb2, h_step_hyp_25704]
      refine (h_eq_hyp_4024 i).trans ?_
      calc _ ≤ (δ ^ 62 + δ ^ 14 + (δ ^ 62 + (δ ^ 43 + k * 0))) * i + (2 * μ + 5) * i :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hi) _
        _ = _ := by ring
        _ ≤ δ ^ 63 * i := Nat.mul_le_mul_right _ h_log_hyp_526
    · rw [h, hbw, h_step_hyp_25704]
      refine (h_step_hyp_28792 i).2.1.trans ?_
      exact (Nat.pow_le_pow_right h1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hi)
    · rw [hbo j a b, Polynomial.coeff_C, if_neg (by omega)]; simp
  have h_step_hyp_41046 : ∀ j : Fin 10, z - 2 ≤ j.val →
      ∑ i ∈ (Rel j).support, mvpolyPolySuppDef_6 ((Rel j).coeff i) ≤ 2 ^ (δ ^ 1534) := by
    intro j hj
    show suppCoeffSumDef_2 (Polynomial.map CoreArithmeticNs2740 (base j)) ≤ _
    rcases h_mem_hyp_3830 j hj with h | h | ⟨h_step_hyp_16642, a, b⟩
    · rw [h, hb2]
      exact (polynomial_rings_le_of_poly_lem_10 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 _ (δ ^ 720) (polynomial_rings_prop_of_poly_lem_4 h_eq_hyp_8934 h_step_hyp_54848 le_rfl)).trans
        (polynomial_rings_le_lem_4 h2 h_le_hyp_3060 (polynomial_rings_le_lem_446 h1 (polynomial_rings_le_lem_1818 h_le_hyp_13940) le_rfl (show 63 + 720 ≤ 783 by norm_num)) (by norm_num) (by norm_num))
    · rw [h, hbw]
      exact (polynomial_rings_le_of_poly_lem_10 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 _ (δ ^ 14) h_eq_hyp_4796).trans (polynomial_rings_le_lem_728 h1 (polynomial_rings_le_lem_4 (e := 315) h2 hN
        (polynomial_rings_le_lem_446 h1 (polynomial_rings_le_lem_1818 h_le_hyp_13940) le_rfl (show 63 + 14 ≤ 77 by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    · rw [hbo j a b, Polynomial.map_C]
      refine (poly_le_lem_10 _).trans ((h_step_hyp_56506 (m j)).trans (polynomial_rings_le_lem_728 h1 (polynomial_rings_le_lem_4 (e := 65) h2 (h_eq_hyp_688 j h_step_hyp_16642).2.2
        (polynomial_rings_le_lem_446 h1 (polynomial_rings_le_lem_1818 h_le_hyp_13940) ((h_eq_hyp_688 j h_step_hyp_16642).2.1.trans (pow_one δ).symm.le) (show 63 + 1 ≤ 64 by norm_num))
        (by norm_num) (by norm_num)) (by norm_num)))

  have hρ : ∏ j ∈ IsPolynomialRingsLePred120 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree ≤ δ ^ 86 := by
    have mvpoly_poly_ideal_exists_lem_42 : IsPolynomialRingsLePred120 (n := 10) (z - 2) = insert core_arithmetic_eq_lem_9840 (insert w (IsPolynomialRingsLePred120 z)) := by
      ext j; simp only [IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, core_arithmetic_eq_lem_9840, Fin.ext_iff]
      omega
    have hn1 : core_arithmetic_eq_lem_9840 ∉ insert w (IsPolynomialRingsLePred120 (n := 10) z) := by
      simp only [IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, core_arithmetic_eq_lem_9840, Fin.ext_iff]; omega
    have hn2 : w ∉ IsPolynomialRingsLePred120 (n := 10) z := by
      simp only [IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [mvpoly_poly_ideal_exists_lem_42, Finset.prod_insert hn1, Finset.prod_insert hn2]
    have e1 : ((Rel core_arithmetic_eq_lem_9840).coeff 0).totalDegree ≤ δ ^ 62 := by
      rw [h_step_hyp_14068, tot_deg_ne_zero_lem_12 _ h_ne_zero_hyp_368, witt_subspace_mem_lem_628 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26]; exact supp_coeff_le_of_mvpoly_poly_lem_80
    have e2 : ((Rel w).coeff 0).totalDegree ≤ δ ^ 14 := by
      show ((Polynomial.map CoreArithmeticNs2740 (base w)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbw, h_step_hyp_25704]; exact (h_step_hyp_28792 0).2.1
    have hcard : (IsPolynomialRingsLePred120 (n := 10) z).card ≤ 8 :=
      (Finset.card_le_card (fun j hj => by
        simp only [IsPolynomialRingsLePred120, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega :
          IsPolynomialRingsLePred120 (n := 10) z ⊆ IsPolynomialRingsLePred120 (n := 10) 2)).trans (by decide)
    have matrix_linear_eq_lem_9940 : ∏ j ∈ IsPolynomialRingsLePred120 (n := 10) z, ((Rel j).coeff 0).totalDegree ≤ δ ^ 8 := by
      refine (Finset.prod_le_pow_card _ _ δ fun j hj => ?_).trans (Nat.pow_le_pow_right h1 hcard)
      have h_step_hyp_16642 : z ≤ j.val := by simpa [IsPolynomialRingsLePred120] using hj
      have a : j ≠ core_arithmetic_eq_lem_9840 := fun h => by rw [h] at h_step_hyp_16642; simp only [core_arithmetic_eq_lem_9840] at h_step_hyp_16642; omega
      have b : j ≠ w := fun h => by rw [h] at h_step_hyp_16642; omega
      show ((Polynomial.map CoreArithmeticNs2740 (base j)).coeff 0).totalDegree ≤ _
      rw [Polynomial.coeff_map, hbo j a b, Polynomial.coeff_C_zero, h_step_hyp_25704]; exact (h_eq_hyp_688 j h_step_hyp_16642).2.1
    calc _ ≤ δ ^ 62 * (δ ^ 14 * δ ^ 8) := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 matrix_linear_eq_lem_9940)
      _ = δ ^ 84 := by rw [← pow_add, ← pow_add]
      _ ≤ δ ^ 86 := Nat.pow_le_pow_right h1 (by norm_num)
  have h_card_hyp_132 : T' * (∏ j ∈ IsPolynomialRingsLePred120 (n := 10) (z - 2), ((Rel j).coeff 0).totalDegree) *
      (10 * D1 + δ ^ 63 * T' + 1) ^ (z - 2) < Fintype.card (Fin z → Fin D1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact polynomial_rings_lt_lem_274 δ K z _ hδ hK1 h_le_hyp_11792 hz2 h_le_hyp_8876 hρ
  obtain ⟨v, abs_sum_le_lem_246, hvb, MatrixLinearNs1012, -, -, hcong⟩ := polynomial_rings_eq_lem_5368 10 (z - 2) T' (δ ^ 63) (10 * D1) (δ ^ 1534) Rel
    (Fin z → Fin D1) (fun ι => monomial (polynomial_rings_exists_lem_34 z D1 ι) (1 : ℤ)) h_step_hyp_43882 IsPolyCoeffNatDegLePred6 (fun ι => tot_deg_sum_le_lem_10 z D1 ι)
    (fun ι => (supp_coeff_sum_le_lem_6 _).trans Nat.one_le_two_pow) h_step_hyp_41046 h_card_hyp_132

  beta_reduce at hcong
  set h_step_hyp_22654 : MvpolyPolyStruct20 := ∑ ι, v ι • monomial (polynomial_rings_exists_lem_34 z D1 ι) (1 : ℤ) with h_has_sum_hyp_2
  refine ⟨T', 10 * D1, by omega, rfl, h_le_hyp_14878, bind₁ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2) h_step_hyp_22654, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨h_step_hyp_63156, h_lt_hyp_2068⟩ := Function.ne_iff.1 abs_sum_le_lem_246
    have e := polynomial_rings_eq_lem_5728 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 h_step_hyp_22654
    rw [h0, map_zero] at e
    have := coeff_sum_eq_lem_58 z D1 h_le_hyp_8876 v h_step_hyp_63156
    rw [← h_has_sum_hyp_2, ← e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact h_lt_hyp_2068 this.symm
  · classical
    refine (vars_bind₁ _ _).trans (Finset.biUnion_subset.2 fun i hi => (abelian_heights_subset_lem_4 core_arithmetic_eq_lem_9840 c2 i).trans ?_)
    have hi' := sum_subset_lem z D1 v hi
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi'
    · simp only [IsPolynomialRingsLtPred94, Finset.mem_filter, Finset.mem_univ, true_and, core_arithmetic_eq_lem_9840]; omega
  · rw [tot_deg_le_lem_104 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26]; exact tot_deg_sum_le_lem z D1 v
  · exact polynomial_rings_prop_of_card_abs_lem_10 δ z D1 T' hδ h_le_hyp_8876 h_le_hyp_10062 (by omega) h_le_hyp_14878 core_arithmetic_eq_lem_9840 w c1 c2 hc1 norm_le_lem_26 v hvb
  · intro p hp hR
    have h_step_hyp_45650 : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 p (ξ i) ≤ 1 := fun i => abelian_heights_le_of_prime_spectrum_val_lem_6 p _ (hp i)
    have h_step_hyp_56478 : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 p ((fun i => aeval ξ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2 i)) i) ≤ 1 :=
      fun i => abelian_heights_le_of_prime_spectrum_lem_10 p ξ h_step_hyp_45650 _
    have hxa : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 p (mvpolyPolyDef_302 y q i) ≤ 1 := fun i => by
      rw [← h_step_hyp_55526 i]; exact abelian_heights_le_of_prime_spectrum_lem_10 p ξ h_step_hyp_45650 _
    have ht : Core.primeSpectrumPrimeSpectrumDef_4 p (q 0 - y 0) ≤ 1 := by rw [← abelian_heights_ne_zero_lem_158 y q]; exact abelian_heights_le_of_prime_spectrum_lem_10 p _ hxa _
    rw [aeval_bind₁]
    refine abelian_heights_prop_of_poly_prime_spectrum_lem_2 p _ h_step_hyp_56478 _ ht T' h_step_hyp_22654 Rel MatrixLinearNs1012 (IsPolynomialRingsLePred120 (z - 2)) hcong ?_
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : Polynomial MvpolyPolyStruct20, ((P.map CoreArithmeticNs2740).map (ev fun i => aeval ξ (IsMvpolyPolyLtPred6 core_arithmetic_eq_lem_9840 c2 i))).eval
        (q 0 - y 0) = (P.map (ev ξ)).eval (q 0 - y 0) := by
      intro P; rw [Polynomial.map_map, hS2, abelian_heights_eq_lem_2542 _ ξ (wittSubspaceDef_454 core_arithmetic_eq_lem_9840 c2) (polynomial_rings_eq_lem_2028 core_arithmetic_eq_lem_9840 c2 _ norm_le_lem_26 ξ)]
    intro j hj
    show Core.primeSpectrumPrimeSpectrumDef_4 p (((Polynomial.map CoreArithmeticNs2740 (base j)).map _).eval _) ≤ _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    have hpos : 0 ≤ Core.primeSpectrumPrimeSpectrumDef_4 p (q 0 - y 0) ^ T' := pow_nonneg (AbsoluteValue.nonneg _ _) _
    have hj' : z - 2 ≤ j.val := by simpa [IsPolynomialRingsLePred120] using hj
    rcases h_mem_hyp_3830 j hj' with h | h | ⟨h_step_hyp_16642, a, b⟩
    · rw [h, hb2]; exact hR
    · rw [h, hbw, h_eq_zero_hyp_124]; simpa using hpos
    · rw [hbo j a b, Polynomial.map_C, Polynomial.eval_C]
      show Core.primeSpectrumPrimeSpectrumDef_4 p (aeval ξ (m j)) ≤ _
      rw [(h_ne_zero_hyp_1726 j h_step_hyp_16642).1]; simpa using hpos

end
end AbelianHeightsNs446.X.PolynomialRingsNs188

namespace AbelianHeightsNs446.X

theorem polynomial_rings_eq_lem_1924 : AbelianHeightsNs446.X.PolyCoeffNatDegStruct6 := AbelianHeightsNs446.X.PolynomialRingsNs188.polynomial_rings_eq_lem_4714

end AbelianHeightsNs446.X
