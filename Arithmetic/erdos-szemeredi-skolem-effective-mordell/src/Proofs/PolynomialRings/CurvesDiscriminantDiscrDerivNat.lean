module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
public import Proofs.CombinatoricsGraph.CorollariesAbsLe2018
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.MatrixLinearRadicalNsRadicalNatDegNe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V.EffectiveForm AbcStatement UniqueFactorizationMonoid
open Corollaries.Curves.MatrixLinearRadicalNs

section Discriminant

private lemma discr_deriv_nat_deg_eq_lem {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma discr_ne_zero_lem {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : IsModel P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have h_eq_hyp_5318 : (P.map φ).Monic := hm.map φ
  have h_step_hyp_19510 : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, h_eq_hyp_5318, witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have IsPolyCoeffNatDegLePred6 : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have h_step_hyp_59266 : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_eq_hyp_5318
      (minpoly.dvd L y witt_subspace_prop_of_mvpoly_poly_lem_138) (by rw [h_step_hyp_19510, IsPolyCoeffNatDegLePred6])
  have hsep : (P.map φ).Separable :=
    h_step_hyp_59266 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have h_step_hyp_22588 : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, h_step_hyp_19510, derivative_map, resultant_map_map, h_step_hyp_22588, map_zero]

private lemma det_nat_deg_le_of_poly_matrix_lem_2 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma discr_nat_deg_le_lem {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have h_eq_hyp_4996 : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact IsPolyCoeffNatDegLePred6.2 _
  have h_step_hyp_43070 : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact h_eq_hyp_4996 _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact IsPolyCoeffNatDegLePred6.2 _
                 · simp
  rw [discr_deriv_nat_deg_eq_lem hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (det_nat_deg_le_of_poly_matrix_lem_2 _ h_step_hyp_43070).trans ?_
  rw [Fintype.card_fin]
  have hn := IsPolyCoeffNatDegLePred6.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section ArtinGaloisNs1996

private def IsMvpolyPolySumLtPred (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def mvpolyPolyAbsDef_86 (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (IsMvpolyPolySumLtPred n g i) * X ^ i

private lemma mvpoly_poly_coeff_ne_lem_2 (n g i : ℕ) : (mvpolyPolyAbsDef_86 n g).coeff i = IsMvpolyPolySumLtPred n g i := by
  simp only [mvpolyPolyAbsDef_86, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold IsMvpolyPolySumLtPred
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def mvpolyPolyDef_1062 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma mvpoly_poly_eq_lem_370 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : mvpolyPolyDef_1062 n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [mvpolyPolyDef_1062, MvPolynomial.optionEquivLeft_X_some]

private lemma mvpoly_poly_eq_lem_338 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    mvpolyPolyDef_1062 n g z (MvPolynomial.X none) = X := by
  simp [mvpolyPolyDef_1062, MvPolynomial.optionEquivLeft_X_none]

private lemma coeff_nat_deg_eq_lem_44 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (mvpolyPolyAbsDef_86 P.natDegree g).map (mvpolyPolyDef_1062 P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, mvpoly_poly_coeff_ne_lem_2]
  unfold IsMvpolyPolySumLtPred
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, mvpoly_poly_eq_lem_370, mvpoly_poly_eq_lem_338]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end ArtinGaloisNs1996

section h_step_hyp_39364
variable {σ : Type}

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_476 {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, Bounded2 b (f.coeff i)) (hh : ∀ i, Bounded2 b (h.coeff i)) :
    ∀ i j, Bounded2 b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, mvpoly_poly_le_lem_90 _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, mvpoly_poly_le_lem_90 _]

end h_step_hyp_39364

section h_step_hyp_7954

private lemma polynomial_rings_eq_lem_2900 (n g i : ℕ) : Bounded2 (2 * g + 2) (IsMvpolyPolySumLtPred n g i) := by
  unfold IsMvpolyPolySumLtPred
  split_ifs with h1 h2
  · have := card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun (j : Fin (g + 1)) _ =>
      witt_subspace_prop_of_mvpoly_poly_lem_190 (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) this
  · have := mvpoly_poly_tot_deg_le_lem_60 (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) this
  · exact mvpoly_poly_le_lem_90 _

private lemma deriv_coeff_prop_lem_2 (n g i : ℕ) (hn : n ≤ g) :
    Bounded2 (3 * g + 2) ((derivative (mvpolyPolyAbsDef_86 n g)).coeff i) := by
  rw [coeff_derivative, mvpoly_poly_coeff_ne_lem_2]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_eq_lem_2900 n g (i + 1)) (mvpoly_poly_tot_deg_le_lem_60 _ habs))
  · have : IsMvpolyPolySumLtPred n g (i + 1) = 0 := by
      unfold IsMvpolyPolySumLtPred
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact mvpoly_poly_le_lem_90 _

variable {F : Type} [Field F] [NumberField F]

private lemma sum_le_lem_770 (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

private lemma coeff_le_lem_48 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height_2 P := by
  unfold height_2
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => log_height_le_lem_88 _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _) hi
    · rw [notMem_support_iff.mp hj, mvpoly_poly_sum_ne_zero_lem_2]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
  · rw [notMem_support_iff.mp hi, coeff_zero, mvpoly_poly_sum_ne_zero_lem_2]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

private lemma discr_coeff_le_of_nat_deg_lem {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (mvpolyPolyAbsDef_86 n g).map (mvpolyPolyDef_1062 n g z) = P := coeff_nat_deg_eq_lem_44 hm IsPolyCoeffNatDegLePred6.2
  set Dg := resultant (mvpolyPolyAbsDef_86 n g) (derivative (mvpolyPolyAbsDef_86 n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = mvpolyPolyDef_1062 n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : Bounded2 (2 * g * (5 * g + 2)) Dg := by
    have := det_card_prop_of_mvpoly_poly_lem_8 _ (polynomial_rings_prop_of_mvpoly_poly_lem_476 (b := 3 * g + 2) (mvpolyPolyAbsDef_86 n g)
      (derivative (mvpolyPolyAbsDef_86 n g)) n (n - 1)
      (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (g := 2 * g + 2) (by omega)
        (by rw [mvpoly_poly_coeff_ne_lem_2]; exact polynomial_rings_eq_lem_2900 n g i))
      (fun i => deriv_coeff_prop_lem_2 n g i IsPolyCoeffNatDegLePred6.1))
    rw [Fintype.card_fin] at this
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ this
    have := IsPolyCoeffNatDegLePred6.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (mvpolyPolyDef_1062 n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [mvpolyPolyDef_1062]
  have h_ne_zero_hyp_280 : 0 ≤ H := (sum_le_lem_770 P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (coeff_le_lem_48 P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast IsPolyCoeffNatDegLePred6.1
  have h_step_hyp_63322 : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, log_height_le_lem_20]
  rw [discr_deriv_nat_deg_eq_lem hm hpos, hres, h_step_hyp_63322, hcoeff]
  refine (sum_le_of_mvpoly_poly_lem_42 (mvpoly_poly_coeff_prop_lem_2 Dg supp_coeff_le_of_mvpoly_poly_lem_80 j) z).trans ?_
  gcongr

end h_step_hyp_7954

section Constants

private lemma polynomial_rings_le_lem_1042 {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    AbelianHeightsNs166.abelianHeightsDef_28 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have convexMeasureDef_696 : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ convexMeasureDef_696
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans matrix_linear_mem_of_mvpoly_poly_lem_134
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.core_arithmetic_le_lem_262 i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      AbelianHeightsNs166.abelianHeightsDef_28 n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold AbelianHeightsNs166.abelianHeightsDef_28
    exact hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_62 h1) (hG.core_arithmetic_le_lem_770 h2)
  have hc1 : AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.tensor_liouville_le_lem_8 hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.tensor_liouville_le_lem_8 hN1 hN1)
  have val_fld_1540 : AbelianHeightsNs166.abelianHeightsDef_28 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.tensor_liouville_le_lem_8 (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have core_arithmetic_eq_lem_23628 := hG.log_le_lem_14 h5 (one 5)
  have h7 := hG.tensor_liouville_le_lem_8 (lv val_fld_1540 (by norm_num)) core_arithmetic_eq_lem_23628
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem polynomial_rings_eq_lem_486 : IsArtinGaloisEqPred1946 := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm IsPolyCoeffNatDegLePred6 hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le IsPolyCoeffNatDegLePred6.1
  have h_ne_zero_hyp_280 : 0 ≤ H := (sum_le_lem_770 P).trans hH
  have hΔ := discr_ne_zero_lem hP hm
  have hD := discr_nat_deg_le_lem hm hpos IsPolyCoeffNatDegLePred6
  obtain ⟨hK1, hK2⟩ := polynomial_rings_le_lem_1042 hL hg
  have hc0 : (0 : ℝ) ≤ AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (discr_coeff_le_of_nat_deg_lem hm hpos IsPolyCoeffNatDegLePred6 hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 h_ne_zero_hyp_280, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, nat_deg_ne_zero_lem_26 _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (coeff_le_of_nat_deg_lem_10 P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((AbelianHeightsNs166.abelianHeightsDef_28 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (AbelianHeightsNs166.abelianHeightsDef_28 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have val_fld_1540 : (0 : ℝ) ≤ AbelianHeightsNs166.abelianHeightsDef_28 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg val_fld_1540 h_ne_zero_hyp_280]

end Corollaries.Curves
