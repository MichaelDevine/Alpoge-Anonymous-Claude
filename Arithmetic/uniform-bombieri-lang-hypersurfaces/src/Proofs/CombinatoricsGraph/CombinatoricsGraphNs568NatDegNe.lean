import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.WittSubspace.CombinatoricsGraphNs568SumLe8
import Proofs.ArtinGalois.ArtinGaloisNs2408LogHeightFinrank
import Proofs.PolynomialRings.PolynomialRingsNs1214MvpolyPolySuppPart2
import Proofs.PolynomialRings.BMvpolyPolyEqPart3
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs2964.CombinatoricsGraphNs568
open Polynomial NumberField Height Module IntermediateField
open ArtinGaloisNs2408 (AlgebraicNumbers log_height_finrank_eq_lem)
open PolynomialRingsNs1172 (T Le tensorLiouvilleDef_134 core_arithmetic_le_lem_5026 core_arithmetic_le_lem_1264)
variable {g : ℕ} {a : AlgebraicNumbers}
theorem nat_deg_ne_zero_lem_6 : MatrixLinearNs1586 g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ sum_le_lem_8 p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), nat_deg_tot_deg_iff_lem.1 b.1, mvpoly_poly_supp_iff_lem_2.symm.trans_le b.2, (mvpoly_poly_coeff_le_lem_158 _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨matrix_linear_eq_lem_120 p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨nat_deg_tot_deg_iff_lem.2 b, mvpoly_poly_supp_iff_lem_2.trans_le c⟩, (mvpoly_poly_coeff_le_lem_158 _).trans d⟩⟩
theorem card_abs_exists_lem_6 (h : PolynomialRingsNs10 g a) : MatrixLinearNs1586 (g + 2) a := let ⟨p, u, b, c, d⟩ := h; nat_deg_ne_zero_lem_6.2 ⟨p, u, by omega, witt_subspace_le_of_coeff_nat_deg_lem b c, d⟩
theorem card_le_of_mvpoly_poly_lem_20 (g : ℕ) : ∃ s : Finset AlgebraicNumbers, {a | MatrixLinearNs1586 g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := PolynomialRingsNs1172.B.PolynomialRingsNs1214.mvpolyPolySuppDef_10 Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (PolynomialRingsNs1172.abs_le_lem_1406 8 ((Nat.add_right_comm _ _ _).trans_le (PolynomialRingsNs1172.abs_le_lem_1774 1 _))).trans_eq (PolynomialRingsNs1172.abs_le_lem_1250 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots AlgebraicNumbers).toFinset).filter (MatrixLinearNs1586 g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (tensorLiouvilleDef_134 1 9 ((Le.coreArithmeticDef_56 (c.trans t)).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := nat_deg_ne_zero_lem_6.1 h
    refine Finset.mem_biUnion.2 ⟨matrix_linear_eq_lem_120 p, f.mem_toFinset.2 ⟨nat_deg_tot_deg_iff_lem.2 b, mvpoly_poly_supp_iff_lem_2.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (nat_deg_tot_deg_iff_lem.1 (f.mem_toFinset.1 m).1)))
theorem IsCoreArithmeticEqPred10 {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem abs_le_of_sum_lem {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have coreArithmeticDef_2504 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.abelian_heights_le_lem_14 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 12 le_rfl)).mul (Le.coreArithmeticDef_56 r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b coreArithmeticDef_2504 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := PureShimuraBounds.K.ArtinGaloisNs2210.witt_subspace_eq_lem_6 i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((IsCoreArithmeticEqPred10 x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (core_arithmetic_le_lem_1264 r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (tensorLiouvilleDef_134 7 12 ?_))
  exact ((coreArithmeticDef_2504.mul coreArithmeticDef_2504).pow (Le.coreArithmeticDef_56 r)).mul (((Le.coreArithmeticDef_56 r).pow (Le.coreArithmeticDef_56 r)).mul (coreArithmeticDef_2504.pow (Le.coreArithmeticDef_56 ((u.trans d).trans r))))
end ArtinGaloisNs2964.CombinatoricsGraphNs568
namespace ArtinGaloisNs2964
open CombinatoricsGraphNs568 Polynomial Module IntermediateField
open ArtinGaloisNs2408 (AlgebraicNumbers log_height_finrank_eq_lem)
open PolynomialRingsNs1172 (T Le tensorLiouvilleDef_134 core_arithmetic_le_lem_5026 core_arithmetic_le_lem_1264)
theorem abelian_heights_le_lem_14 : CoreArithmeticNs938 := fun g => by
  obtain ⟨s, e, c⟩ := card_le_of_mvpoly_poly_lem_20 g
  choose! P p0 p1 p2 core_arithmetic_ne_zero_lem_70 using fun a (h : MatrixLinearNs1586 g a) => nat_deg_ne_zero_lem_6.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (core_arithmetic_ne_zero_lem_70 z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (ArtinGaloisNs220 g) := by
    rw [ArtinGaloisNs220, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (ArtinGaloisNs220 g) ≤ T 12 g := by
    rw [ArtinGaloisNs220, e]
    exact (CombinatoricsGraphNs568.inj_exists_of_matrix_lem s q).trans (tensorLiouvilleDef_134 2 10 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 10 le_rfl)).pow (Le.coreArithmeticDef_56 c)))
  haveI sum_exists_of_lin_indep_lem : NumberField (ArtinGaloisNs220 g) := { to_finiteDimensional := fd }
  have hq : ∀ x : ArtinGaloisNs220 g, log_height_finrank_eq_lem x.1 = Height.logHeight₁ x / finrank ℚ (ArtinGaloisNs220 g) := ArtinGaloisNs2408.ArtinGaloisNs1898.log_height_finrank_lt_lem_6 ⟨ArtinGaloisNs220 g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (ArtinGaloisNs220 g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (ArtinGaloisNs220 g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (ArtinGaloisNs220 g) AlgebraicNumbers).toIntAlgHom
  have m : ∀ a, MatrixLinearNs1586 g a → a ∈ (ArtinGaloisNs220 g) := fun a h => subset_adjoin ℚ {a | MatrixLinearNs1586 g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (ArtinGaloisNs220 g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (core_arithmetic_ne_zero_lem_70 a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => card_abs_exists_lem_6, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    sum_exists_of_lin_indep_lem, core_arithmetic_le_lem_1264 r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := abs_le_of_sum_lem (K := (ArtinGaloisNs220 g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact PolynomialRingsNs1172.B.Z.polynomial_rings_le_lem_1924 (card_abs_exists_lem_6 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (tensorLiouvilleDef_134 1 19 ((Le.coreArithmeticDef_56 le_rfl).add Le.abelian_heights_le_lem_14))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact PolynomialRingsNs1172.B.Z.mvpoly_poly_eq_lem_126 _
    · exact PolynomialRingsNs1172.B.Z.polynomial_rings_eq_lem_468 (PolynomialRingsNs1172.B.Z.mvpoly_poly_eq_lem_672 (PolynomialRingsNs1172.B.Z.mvpoly_poly_eq_lem_126 _)) (PolynomialRingsNs1172.B.Z.coreArithmeticDef_2754 (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (ArtinGaloisNs220 g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, MatrixLinearNs1586 g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (matrix_linear_eq_lem_10600 (K := (ArtinGaloisNs220 g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (ArtinGaloisNs220 g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (PolynomialRingsNs1172.core_arithmetic_le_lem_6122 12 g)) (core_arithmetic_le_lem_1264 c)
      (tensorLiouvilleDef_134 2 0 (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 le_rfl)))) r).trans (tensorLiouvilleDef_134 4 12 (Le.pow Le.abelian_heights_le_lem_14 ((Le.coreArithmeticDef_56 le_rfl).pow Le.abelian_heights_le_lem_14)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end ArtinGaloisNs2964
