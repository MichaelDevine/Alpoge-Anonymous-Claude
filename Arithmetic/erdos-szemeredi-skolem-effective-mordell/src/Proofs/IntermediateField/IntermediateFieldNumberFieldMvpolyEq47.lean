module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
public import Proofs.NumberField.NumberFieldMvpolyMatrixLe33
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyPoly68

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V.aux_sym_7037 aux_sym_4157 UniqueFactorizationMonoid
open AuxNs3019.AuxNs6255.NumberFieldMvpolyNs22

section Discriminant

private lemma poly_eq_lem_182 {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma ne_zero_of_poly_lem {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : AuxNs6188 P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have h_step_30683 : (P.map φ).Monic := hm.map φ
  have h_step_17269 : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have aux_sym_5102 : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, h_step_30683, aux_sym_5102⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have aux_sym_8921 : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have h_step_52439 : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_30683
      (minpoly.dvd L y aux_sym_5102) (by rw [h_step_17269, aux_sym_8921])
  have hsep : (P.map φ).Separable :=
    h_step_52439 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have h_step_19977 : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, h_step_17269, derivative_map, resultant_map_map, h_step_19977, map_zero]

private lemma poly_det_le_lem {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma poly_le_lem_105 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (aux_sym_8921 : auxDef_682 P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have h_step_28935 : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact aux_sym_8921.2 _
  have h_step_38030 : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact h_step_28935 _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact aux_sym_8921.2 _
                 · simp
  rw [poly_eq_lem_182 hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (poly_det_le_lem _ h_step_38030).trans ?_
  rw [Fintype.card_fin]
  have hn := aux_sym_8921.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section AuxNs4317

private def mvpolyOptionSumDef_7 (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def mvpolyOptionDef_26 (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (mvpolyOptionSumDef_7 n g i) * X ^ i

private lemma coeff_eq_lem_181 (n g i : ℕ) : (mvpolyOptionDef_26 n g).coeff i = mvpolyOptionSumDef_7 n g i := by
  simp only [mvpolyOptionDef_26, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold mvpolyOptionSumDef_7
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def mvpolyRingHomAevalDef_7 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma mvpoly_eq_lem_33 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : mvpolyRingHomAevalDef_7 n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [mvpolyRingHomAevalDef_7, MvPolynomial.optionEquivLeft_X_some]

private lemma mvpoly_eq_lem_31 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    mvpolyRingHomAevalDef_7 n g z (MvPolynomial.X none) = X := by
  simp [mvpolyRingHomAevalDef_7, MvPolynomial.optionEquivLeft_X_none]

private lemma poly_coeff_eq_lem_32 {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (mvpolyOptionDef_26 P.natDegree g).map (mvpolyRingHomAevalDef_7 P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, coeff_eq_lem_181]
  unfold mvpolyOptionSumDef_7
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, mvpoly_eq_lem_33, mvpoly_eq_lem_31]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end AuxNs4317

section h_step_34785
variable {σ : Type}

private lemma of_mvpoly_coeff_lem_6 {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, aux_sym_388 b (f.coeff i)) (hh : ∀ i, aux_sym_388 b (h.coeff i)) :
    ∀ i j, aux_sym_388 b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, mvpoly_lem_83 _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, mvpoly_lem_83 _]

end h_step_34785

section h_step_6989

private lemma aux_lem_13084 (n g i : ℕ) : aux_sym_388 (2 * g + 2) (mvpolyOptionSumDef_7 n g i) := by
  unfold mvpolyOptionSumDef_7
  split_ifs with h1 h2
  · have := sum_of_mvpoly_lem_2 Finset.univ _ fun (j : Fin (g + 1)) _ =>
      aux_sym_6714 (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (aux_lem_8754 (mvpoly_lem_226 (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (aux_lem_9332 (mvpoly_lem_226 none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact aux_sym_6714 (by omega) this
  · have := mvpoly_lem_66 (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact aux_sym_6714 (by omega) this
  · exact mvpoly_lem_83 _

private lemma coeff_lem_73 (n g i : ℕ) (hn : n ≤ g) :
    aux_sym_388 (3 * g + 2) ((derivative (mvpolyOptionDef_26 n g)).coeff i) := by
  rw [coeff_derivative, coeff_eq_lem_181]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact aux_sym_6714 (by omega) (aux_lem_8754 (aux_lem_13084 n g (i + 1)) (mvpoly_lem_66 _ habs))
  · have : mvpolyOptionSumDef_7 n g (i + 1) = 0 := by
      unfold mvpolyOptionSumDef_7
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact mvpoly_lem_83 _

variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_5700 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _

private lemma coeff_le_of_poly_lem_8 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ aux_decl_136 P := by
  unfold aux_decl_136
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => aux_sym_6339 _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _) hi
    · rw [notMem_support_iff.mp hj, aux_sym_2091]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  · rw [notMem_support_iff.mp hi, coeff_zero, aux_sym_2091]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _

private lemma coeff_le_of_poly_lem_45 {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (mvpolyOptionDef_26 n g).map (mvpolyRingHomAevalDef_7 n g z) = P := poly_coeff_eq_lem_32 hm aux_sym_8921.2
  set Dg := resultant (mvpolyOptionDef_26 n g) (derivative (mvpolyOptionDef_26 n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = mvpolyRingHomAevalDef_7 n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have aux_sym_7917 : aux_sym_388 (2 * g * (5 * g + 2)) Dg := by
    have := det_of_mvpoly_matrix_lem_9 _ (of_mvpoly_coeff_lem_6 (b := 3 * g + 2) (mvpolyOptionDef_26 n g)
      (derivative (mvpolyOptionDef_26 n g)) n (n - 1)
      (fun i => aux_sym_6714 (g := 2 * g + 2) (by omega)
        (by rw [coeff_eq_lem_181]; exact aux_lem_13084 n g i))
      (fun i => coeff_lem_73 n g i aux_sym_8921.1))
    rw [Fintype.card_fin] at this
    refine aux_sym_6714 ?_ this
    have := aux_sym_8921.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (mvpolyRingHomAevalDef_7 n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [mvpolyRingHomAevalDef_7]
  have h_step_8519 : 0 ≤ H := (aux_sym_5700 P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (coeff_le_of_poly_lem_8 P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast aux_sym_8921.1
  have h_step_56076 : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, aux_sym_1665]
  rw [poly_eq_lem_182 hm hpos, hres, h_step_56076, hcoeff]
  refine (aeval_sum_le_of_mvpoly_lem_2 (mvpoly_coeff_of_option_lem Dg aux_sym_7917 j) z).trans ?_
  gcongr

end h_step_6989

section Constants

private lemma aux_le_lem_5718 {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    AuxNs1947.auxDef_505 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have aux_sym_8728 : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have aux_sym_7269 : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ aux_sym_8728
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans aux_sym_7269
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.aux_sym_582 i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      AuxNs1947.auxDef_505 n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold AuxNs1947.auxDef_505
    exact hG.aux_sym_351 (hG.aux_le_lem_55 h1) (hG.aux_sym_1341 h2)
  have hc1 : AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.aux_sym_351 hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.aux_sym_351 hN1 hN1)
  have aux_sym_2752 : AuxNs1947.auxDef_505 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.aux_sym_351 (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have aux_sym_10106 := hG.aux_sym_266 h5 (one 5)
  have h7 := hG.aux_sym_351 (lv aux_sym_2752 (by norm_num)) aux_sym_10106
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem aux_lem_2401 : auxDef_12309 := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm aux_sym_8921 hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le aux_sym_8921.1
  have h_step_8519 : 0 ≤ H := (aux_sym_5700 P).trans hH
  have hΔ := ne_zero_of_poly_lem hP hm
  have hD := poly_le_lem_105 hm hpos aux_sym_8921
  obtain ⟨hK1, hK2⟩ := aux_le_lem_5718 hL hg
  have hc0 : (0 : ℝ) ≤ AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (coeff_le_of_poly_lem_45 hm hpos aux_sym_8921 hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 h_step_8519, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, poly_lem_90 _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (coeff_le_of_poly_lem_35 P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((AuxNs1947.auxDef_505 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (AuxNs1947.auxDef_505 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have aux_sym_2752 : (0 : ℝ) ≤ AuxNs1947.auxDef_505 (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg aux_sym_2752 h_step_8519]

end AuxNs3019.AuxNs6255
