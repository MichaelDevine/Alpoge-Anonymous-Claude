import Proofs.MatrixLinear.MatrixLinearNs2648MvpolyPolySubmodule
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.SchemesCurves.PolynomialRingsNs1864MvpolyPolyTot
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.PureShimuraBoundsAbs436

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1864
open MvPolynomial Matrix ArtinGaloisNs2270 K K.MatrixLinearNs2644
open PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_le_of_abs_lem_8 polynomial_rings_le_lem_102 card_sum_prod_le_lem_10 prod_le_of_card_lem_2 card_sum_le_lem_134 polynomial_rings_eq_lem_1320 card_prod_mem_lem_46 card_supp_le_of_tot_deg_lem_6)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem polynomial_rings_eq_lem_1446 (b : ContainsSpecialLinear R) (h : k ≤ 16384 := by omega) : PolynomialRingsNs274.tensorPower^[k] (A j R) ≤ A (j + 1) R := (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 b) h).trans_eq core_arithmetic_eq_lem_4466.symm
omit [Fintype σ] in
theorem polynomial_rings_iff_of_mvpoly_poly_lem_104 (b : ContainsSpecialLinear R) {P : MvPolynomial σ ℤ} : MatrixLinearNs466 R P ↔ PolynomialRingsNs8 R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => polynomial_rings_le_of_abs_lem_8 (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((norm_le_lem_130 R _ (coeff_ne_zero_lem_18 (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem card_le_of_mvpoly_poly_lem_20 (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, MatrixLinearNs466 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (IsAbelianHeightsLePred24 b (a := 1) (by norm_num))
  exact tensorPower b (.trans (by omega) (ad b o (IsIdealAbsExistsPred le_rfl))) (tensorPower b o (IsIdealAbsExistsPred n))
omit [Fintype σ] in
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (mvpolyPolyDef_976 : CardStruct10) (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, PolynomialRingsNs410 R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := (mvpolyPolyDef_976 κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using h_val_hyp_172)
  exacts [⟨y, y2, c, (i _).1 core_arithmetic_le_lem_1694⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 core_arithmetic_le_lem_1694⟩]
theorem mvpoly_poly_sum_eq_lem_26 (mvpolyPolyDef_976 : CardStruct10) (B : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, MatrixLinearNs466 R (f i)) (h' : MatrixLinearNs466 R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, MatrixLinearNs466 (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := IsAbelianHeightsLePred24 B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have sumDef_142 : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, MatrixLinearNs466 R P → PolynomialRingsNs8 R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (PolynomialRingsNs410 R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (coeff_ne_zero_lem_18 (algebraMap ℤ ℚ) (((polynomial_rings_iff_of_mvpoly_poly_lem_104 B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := mvpoly_poly_tot_deg_le_lem_90 (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q sumDef_142).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((MatrixLinearNs2648.mvpoly_poly_submodule_exists_lem_22 (M := M) (b := A 2 R) (IsAbelianHeightsLePred24 B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (MatrixLinearNs2648.matrix_det_card_le_lem_8 (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq core_arithmetic_eq_lem_4466.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have h_lt_hyp_1872 : ∀ i, (c i).support.card ≤ A 5 R := fun i => (card_supp_le_of_tot_deg_lem_6 (IsIdealAbsExistsPred n) (c1 i)).trans (polynomial_rings_eq_lem_1446 (k := 1) B)
  have h_eq_hyp_2792 : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_lt_hyp_1872 i).trans (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred n') le_rfl)
  have wittMvpolyPolyDef_84 : PolynomialRingsNs8 (A 3 R) (q b ^ A 2 R) := by
    have := card_prod_mem_lem_46 (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (IsIdealAbsExistsPred n) (Finset.card_range _).le fun _ _ => polynomial_rings_eq_lem_1320 (qs b h') (IsIdealAbsExistsPred le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact polynomial_rings_eq_lem_1320 this (polynomial_rings_eq_lem_1446 B)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 (κ := Option (Σ i, (c i).support)) (R := A 7 R) mvpolyPolyDef_976 (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B h_eq_hyp_2792 o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact polynomial_rings_le_lem_1476 (wittMvpolyPolyDef_84.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [polynomial_rings_le_lem_1476 ((qs _ (h _)).2 _) (IsIdealAbsExistsPred le_rfl), polynomial_rings_le_lem_102 o]) ((matrix_linear_mem_lem_244 _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace core_arithmetic_le_lem_1694 : ∀ t, |y t| ≤ A 8 R := fun t => (core_arithmetic_le_lem_1694 t).trans_eq (congrArg _ core_arithmetic_le_lem_2860)
  replace h_val_hyp_172 := (matrix_linear_mem_lem_244 _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans h_val_hyp_172
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (core_arithmetic_le_lem_1694 none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), core_arithmetic_le_lem_602 fun _ => core_arithmetic_le_lem_1694 _⟩, sumDef_142 ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right h_val_hyp_172]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem polynomial_rings_prop_of_mvpoly_poly_lem_102 (b : ContainsSpecialLinear R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : MatrixLinearNs466 R P) :
    MatrixLinearNs466 (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ MatrixLinearNs466 (A 5 R) (IsMvpolyPolyDerivEqPred2 P) := by
  have o : ∀ {j}, 2 ≤ A j R := IsAbelianHeightsLePred24 b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, PolynomialRingsNs8 (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.mvpoly_poly_card_le_lem_42 (R := A 2 R) (up ((card_supp_le_of_tot_deg_lem_6 n h.1).trans (polynomial_rings_eq_lem_1446 (j := 0) (k := 1) b))) fun m q => (polynomial_rings_iff_of_mvpoly_poly_lem_104 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)).1 ?_) (polynomial_rings_eq_lem_1446 b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (IsIdealAbsExistsPred ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (core_arithmetic_le_lem_90 b (j := 1) (IsIdealAbsExistsPred le_rfl) (IsIdealAbsExistsPred le_rfl))))
    · simp
  exact ⟨(polynomial_rings_iff_of_mvpoly_poly_lem_104 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)).2 (polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 Sum.inl_injective ((polynomial_rings_iff_of_mvpoly_poly_lem_104 b).1 h)) (IsIdealAbsExistsPred le_rfl)), (polynomial_rings_iff_of_mvpoly_poly_lem_104 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)).2 (polynomial_rings_eq_lem_1320
    (PolynomialRingsNs274.mvpoly_poly_card_le_lem_42 (R := A 4 R) (IsIdealAbsExistsPred n) fun i _ => polynomial_rings_eq_lem_1320 (PolynomialRingsNs274.polynomial_rings_eq_lem_1784 n' (PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 Sum.inl_injective (this i)) (PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (one_le_two.trans o) _) o)
      (polynomial_rings_eq_lem_1446 b)) (polynomial_rings_eq_lem_1446 b))⟩

end PureShimuraBounds.PolynomialRingsNs1864
