import Proofs.NumberField.NumberFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldPlaceFinrankEq41

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial _root_.NumberField _root_.aux_sym_4157 aux_sym_5167.V.aux_sym_7037 Module Height

private lemma finrank_alg_hom_eq_of_number_field_lem_2 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have aux_sym_7047 : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← aux_sym_7047,
      AuxNs4098.finrank_alg_hom_eq_lem_13]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]

private lemma alg_hom_eq_of_number_field_lem_5 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_2575 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have aux_sym_8921 : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [finrank_alg_hom_eq_of_number_field_lem_2, aux_sym_8921]
  field_simp

private lemma le_of_number_field_lem_62 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma eq_zero_of_number_field_lem_11 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]

private lemma sum_lt_lem_27 {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) →
    (∀ j, d' j < B) → ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n,
        e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
          Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := sum_lt_lem_27 (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _)
        (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j

private lemma sum_lt_lem_4 {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j,
    d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n,
        d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
        (sum_lt_lem_4 (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega

section Substitution

variable {F ι : Type} [Field F] [Fintype ι]

private def sumDef_186 (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)

private def aux_sym_2441 (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))

private lemma poly_eq_lem_129 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    aux_sym_2441 g (monomial m c) = Polynomial.C c * Polynomial.X ^ sumDef_186 g m := by
  rw [aux_sym_2441, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, sumDef_186]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma coeff_sum_eq_of_mvpoly_lem_76 (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (aux_sym_2441 g Q).coeff k = ∑ m ∈ Q.support, if k = sumDef_186 g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [poly_eq_lem_129, Polynomial.coeff_C_mul_X_pow]

private lemma sum_eq_lem_361 (g : ℕ) (m : ι →₀ ℕ) :
    sumDef_186 g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j =>
      m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this

private lemma aux_eq_lem_10990 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : sumDef_186 g m = sumDef_186 g m') : m = m' := by
  rw [sum_eq_lem_361, sum_eq_lem_361] at h
  have hd := sum_lt_lem_27 _ _ (fun j => Nat.lt_succ_of_le (hm _))
      (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)

private lemma aux_lt_lem_299 (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    sumDef_186 g m < (g + 1) ^ Fintype.card ι := by
  rw [sum_eq_lem_361]
  exact sum_lt_lem_4 _ fun j => Nat.lt_succ_of_le (hm _)

omit [Fintype ι] in
private lemma aux_lem_33159 {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)

private lemma coeff_eq_of_mvpoly_lem_39 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (aux_sym_2441 g Q).coeff (sumDef_186 g m) = Q.coeff m := by
  rw [coeff_sum_eq_of_mvpoly_lem_76, Finset.sum_eq_single m]
  · simp
  · intro m' hm' aux_sym_8036
    rw [ite_eq_right_iff]
    intro h
    exact absurd (aux_eq_lem_10990 g (hQ m' hm') (hQ m hm) h.symm) aux_sym_8036
  · intro h
    exact absurd hm h

private lemma aux_sym_4589 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    (k : ℕ) :
    (aux_sym_2441 g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = sumDef_186 g m ∧ (aux_sym_2441 g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = sumDef_186 g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, coeff_eq_of_mvpoly_lem_39 g hQ hm⟩
  · left
    rw [coeff_sum_eq_of_mvpoly_lem_76]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h

end Substitution

private def mvpolySumDef_17 (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)

private lemma coeff_lt_lem_6 (D j : ℕ) :
    (mvpolySumDef_17 D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [mvpolySumDef_17, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega

private lemma mvpoly_lem_226 {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) :
    aux_sym_388 D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private lemma aux_lem_11838 {D : ℕ} (hD : 1 ≤ D) : AuxNs4315 D (mvpolySumDef_17 D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [coeff_lt_lem_6]
    split_ifs
    · omega
    · rfl
  · rw [coeff_lt_lem_6]
    split_ifs
    · exact mvpoly_lem_226 hD _
    · exact ⟨by simp, by simp⟩

private lemma aux_le_lem_6085 {G : ℕ → ℕ} (hR : aux_sym_5167.V.aux_sym_7037.AuxNs5666.AuxNs1919 G) {D : ℕ} (hD : 1 ≤ D) {L
    : Type}
    [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (aux_sym_8921 : q.natDegree ≤ D) {x : L}
        (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (mvpolySumDef_17 D)
      (aux_lem_11838 hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [coeff_lt_lem_6]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [mvpolySumDef_17, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k),
        ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx

private lemma aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _

private lemma sum_le_of_finset_lem_17 {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (aux_le_lem_4107 _ _).trans (Nat.add_le_add_left ih _)

private lemma aux_lem_27877 (σ : Type) [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ =>
        isHomogeneous_X ℤ i

private lemma aux_lem_11974 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    aux_sym_388 D (esymm σ ℤ j) := by
  classical
  refine ⟨(aux_lem_27877 σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (sum_le_of_finset_lem_17 _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ

private lemma of_card_lem_38 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    aux_sym_388 D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := aux_lem_11974 (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩

private lemma aux_ne_zero_lem_884 {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b)
    (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]

private lemma coeff_le_of_number_field_poly_lem_3 {G : ℕ → ℕ} (hR : aux_sym_5167.V.aux_sym_7037.AuxNs5666.AuxNs1919 G) (hQ :
    aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G) {D : ℕ}
    (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0)
    (aux_sym_8921 : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (le_of_number_field_lem_62 _).trans (hh 0)
  have h_step_21301 : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have h_step_54229 : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have h_step_2102 : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL h_step_2102
  have aux_sym_5102 : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤
      G D * (1 + (D + 1) * h) := by
    intro x hx
    have h_step_13698 : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact aux_sym_8921
    refine (aux_le_lem_6085 hR hD _ hpL h_step_13698 ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k :
          Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, alg_hom_eq_of_number_field_lem_5]
            exact hh k
      _ = (D + 1) * h := by simp
  have h_step_38491 : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans aux_sym_8921
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), eq_zero_of_number_field_lem_11]
    positivity
  have h_step_14600 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have aux_sym_1276 : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree :=
      Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have aux_sym_6589 : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, aux_sym_1276]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [aux_sym_1276]), aux_sym_1276,
        map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, aux_sym_6589, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact h_step_38491
  have hquot : AuxNs6360 D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ h_step_14600
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      of_card_lem_38 hσ (by omega), of_card_lem_38 hσ (by omega), ?_, ?_⟩
    · exact (aux_ne_zero_lem_884 h1 (hcoeff k hk)).1
    · exact (aux_ne_zero_lem_884 h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => aux_sym_5102 _
            (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL h_step_2102)
                (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast h_step_38491
  rw [← alg_hom_eq_of_number_field_lem_5 F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr

private lemma aux_le_lem_7524 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') {g D : ℕ} (hD : D ≤ aux_sym_6031 a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, h_step_19720⟩, h_step_256⟩ := hs
  have aux_sym_8526 : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_step_19720 b)
  have h_step_25556 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (aux_sym_8526 _)
  have h_step_12033 : D ≤ G (G g) := hD.trans ((h_step_19720 g).trans (aux_sym_8526 _))
  have h_step_21301 : G D ≤ G (G g) := hmono (hD.trans (h_step_19720 g))
  have aux_sym_8159 : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ aux_sym_6031 a (G (G g)) := by
    unfold aux_sym_6031
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) *
        (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := aux_sym_8159.trans (hfy.trans (h_step_19720 _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact h_step_25556 6 _
    _ ≤ G' g := h_step_256 g

private lemma aux_le_lem_2071 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') {g D : ℕ}
    (hD : D ≤ aux_sym_6031 a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_le_lem_7524 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have h_step_21353 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤
        (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)

private lemma aux_le_lem_4534 (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ aux_sym_6031 a g := by
  unfold aux_sym_6031
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem aux_lem_10594 : auxDef_11090 := by
  intro a G G' aux_sym_5024 hR hQ g F ι _ _ _ P W h hι hP aux_sym_8921 h_step_36023 h_step_18222 aux_sym_3753 α
  classical
  obtain ⟨α₀, hα₀⟩ := aux_sym_3753
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have h_step_30850 : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have h_step_16 : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := h_step_18222
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain h_step_30850 hV0] at aux_sym_8921
    omega
  have hPb := aux_lem_33159 aux_sym_8921
  have h_step_39649 := aux_lem_33159 h_step_16
  have aux_sym_4200 : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → sumDef_186 g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (aux_lt_lem_299 g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : aux_sym_2441 (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := coeff_eq_of_mvpoly_lem_39 g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (aux_sym_2441 (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases aux_sym_4589 g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (aux_sym_4200 m (hPb m hm)).le)
  have aux_sym_8602 : 0 ≤ h := (le_of_number_field_lem_62 _).trans (h_step_36023 0)
  have hph : ∀ k, ht ((aux_sym_2441 (F := F) g P).coeff k) ≤ h := fun k => by
    rcases aux_sym_4589 g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, eq_zero_of_number_field_lem_11]
      exact aux_sym_8602
    · rw [he]
      exact h_step_36023 m
  have h_step_53831 : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (aux_sym_2441 (F := F) g W).coeff (sumDef_186 g α₀) = 1 := by
    rw [coeff_eq_of_mvpoly_lem_39 g h_step_39649 h_step_53831, hα₀]
  have key := coeff_le_of_number_field_poly_lem_3 hR hQ hD _ _ hp hpdeg hph (map_dvd (aux_sym_2441 g) h_step_18222) hk₀
  have hnum := aux_le_lem_2071 aux_sym_5024 (aux_le_lem_4534 a g) aux_sym_8602
  by_cases hα : α ∈ W.support
  · rw [← coeff_eq_of_mvpoly_lem_39 g h_step_39649 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, eq_zero_of_number_field_lem_11]
    positivity

end aux_sym_4781.aux_sym_9190.AuxNs896
