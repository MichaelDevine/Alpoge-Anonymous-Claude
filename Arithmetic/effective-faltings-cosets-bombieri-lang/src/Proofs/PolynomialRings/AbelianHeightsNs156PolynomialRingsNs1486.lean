module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private def PolynomialRingsNs1486 (k B D : ℕ) (p : MvPolynomial (Fin 2) F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (d : ι → Fin 2 →₀ ℕ) (c : ι → F), Fintype.card ι ≤ k ∧
    (∀ i, ht (c i) ≤ B) ∧ (∀ i, d i 0 + d i 1 ≤ D) ∧ p = ∑ i, monomial (d i) (c i)

private theorem PolynomialRingsNs1486.mono {k B D k' B' D' : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : PolynomialRingsNs1486 k B D p) (hk : k ≤ k') (hB : B ≤ B') (hD : D ≤ D') :
    PolynomialRingsNs1486 k' B' D' p := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  exact ⟨ι, _, d, c, hι.trans hk, fun i => (hc i).trans (by exact_mod_cast hB),
    fun i => (hd i).trans hD, rfl⟩

private theorem mvpoly_poly_eq_lem_792 {c : F} {B : ℕ} (hc : ht c ≤ B) : PolynomialRingsNs1486 1 B 0 (C c) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => c, by simp, fun _ => hc, fun _ => by simp,
    by simp⟩

private theorem mvpoly_poly_eq_lem_1988 (B D : ℕ) : PolynomialRingsNs1486 0 B D (0 : MvPolynomial (Fin 2) F) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp, fun i => i.elim, fun i => i.elim,
    by simp⟩

private theorem PolynomialRingsNs1486.add {k k' B D : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : PolynomialRingsNs1486 k B D p) (hq : PolynomialRingsNs1486 k' B D q) :
    PolynomialRingsNs1486 (k + k') B D (p + q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim d e, Sum.elim c a, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rintro (i | j)
    exacts [hc i, ha j]
  · rintro (i | j)
    exacts [hd i, he j]
  · rw [Fintype.sum_sum_type]
    rfl

private theorem PolynomialRingsNs1486.mul {k B D k' B' D' : ℕ} {p q : MvPolynomial (Fin 2) F}
    (hp : PolynomialRingsNs1486 k B D p) (hq : PolynomialRingsNs1486 k' B' D' q) :
    PolynomialRingsNs1486 (k * k') (B + B') (D + D') (p * q) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  obtain ⟨κ, _, e, a, hκ, ha, he, rfl⟩ := hq
  refine ⟨ι × κ, inferInstance, fun x => d x.1 + e x.2, fun x => c x.1 * a x.2, ?_,
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hι hκ
  · push_cast
    exact (log_height_le_lem_132 _ _).trans (add_le_add (hc x.1) (ha x.2))
  · simp only [Finsupp.add_apply]
    have := hd x.1
    have := he x.2
    omega
  · rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [monomial_mul_monomial]

private theorem mvpoly_poly_eq_lem_458 : PolynomialRingsNs1486 1 0 0 (1 : MvPolynomial (Fin 2) F) := by
  simpa using mvpoly_poly_eq_lem_792 (c := (1 : F)) (B := 0) (by simp)

private theorem PolynomialRingsNs1486.pow {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : PolynomialRingsNs1486 k B D p) (n : ℕ) : PolynomialRingsNs1486 (k ^ n) (n * B) (n * D) (p ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_eq_lem_458
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp

private theorem card_sum_mem_of_mvpoly_poly_lem_22 {ι : Type} {k B D : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial (Fin 2) F} (hf : ∀ i ∈ s, PolynomialRingsNs1486 k B D (f i)) :
    PolynomialRingsNs1486 (s.card * k) B D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_1988 B D
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rwa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]

private theorem log_sum_le_lem_126 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (f a) (∑ i ∈ s, f i)]

private theorem PolynomialRingsNs1486.polynomial_rings_prop_of_finrank_lem {k B D : ℕ} {p : MvPolynomial (Fin 2) F}
    (hp : PolynomialRingsNs1486 k B D p) :
    p.totalDegree ≤ D ∧ ∀ m, ht (p.coeff m) ≤ k * ((B : ℝ) + 1) := by
  obtain ⟨ι, _, d, c, hι, hc, hd, rfl⟩ := hp
  refine ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_monomial_le _ _).trans ?_,
    fun m => ?_⟩
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact hd i
  · have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    rw [coeff_sum]
    simp only [coeff_monomial]
    refine (log_sum_le_lem_126 _ _).trans ?_
    calc ∑ i, (ht (if d i = m then c i else 0) + Real.log 2) ≤ ∑ _i : ι, ((B : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ diff_on_diff_exists_lem_8
          split_ifs
          exacts [hc i, by simp]
      _ ≤ k * ((B : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr

omit [NumberField F] in
private theorem tot_deg_le_of_mvpoly_poly_lem_2 {P : MvPolynomial (Fin 2) F} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have h := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

omit [NumberField F] in
private theorem card_supp_le_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin 2) F} {g : ℕ} (hP : P.totalDegree ≤ g) :
    P.support.card ≤ (g + 1) ^ 2 := by
  calc P.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) ?_ ?_
        · intro m hm
          have := tot_deg_le_of_mvpoly_poly_lem_2 (Finset.mem_coe.1 hm)
          simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
          omega
        · intro m _ m' _ h
          simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          exacts [h.1, h.2]
    _ = (g + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1094 {g : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : AbelianHeightsFieldNs4 g P) : PolynomialRingsNs1486 ((g + 1) ^ 2) g g P :=
  ⟨P.support, inferInstance, fun m => m.1, fun m => P.coeff m.1,
    by simpa using card_supp_le_of_mvpoly_poly_lem_30 hP.1, fun _ => hP.2 _,
    fun m => (tot_deg_le_of_mvpoly_poly_lem_2 m.2).trans hP.1,
    by rw [Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)]; exact P.as_sum⟩

omit [NumberField F] in
private theorem supp_coeff_mem_of_mvpoly_poly_lem_34 (P : MvPolynomial (Fin 2) F) (Q : Fin 2 → MvPolynomial (Fin 2) F) :
    bind₁ Q P = ∑ m ∈ P.support, C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1) := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bind₁_monomial, Finset.prod_subset (Finset.subset_univ _), Fin.prod_univ_two]
  intro i _ hi
  rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

theorem supp_coeff_mem_lem_18 : IsAbelianHeightsEqPred278 := by
  intro G G' hG g F _ _ P Q hP hQ
  have h_abs_hyp_36 : ∀ m ∈ P.support, PolynomialRingsNs1486 (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g)
      (g + (g * g + g * g)) (g * g + g * g) (C (P.coeff m) * (Q 0 ^ m 0 * Q 1 ^ m 1)) := by
    intro m hm
    have IsPolyCoeffNatDegLePred6 := (tot_deg_le_of_mvpoly_poly_lem_2 hm).trans hP.1
    have deriv_coeff_nat_deg_le_lem_6 (i : Fin 2) (hi : m i ≤ g) :
        PolynomialRingsNs1486 (((g + 1) ^ 2) ^ g) (g * g) (g * g) (Q i ^ m i) :=
      ((polynomial_rings_prop_of_mvpoly_poly_lem_1094 (hQ i)).pow (m i)).mono
        (Nat.pow_le_pow_right (by positivity) hi) (Nat.mul_le_mul_right _ hi)
        (Nat.mul_le_mul_right _ hi)
    exact ((mvpoly_poly_eq_lem_792 (hP.2 m)).mul ((deriv_coeff_nat_deg_le_lem_6 0 (by omega)).mul (deriv_coeff_nat_deg_le_lem_6 1 (by omega)))).mono
      (one_mul _).le le_rfl (zero_add _).le
  have hsum := ((card_sum_mem_of_mvpoly_poly_lem_22 _ h_abs_hyp_36).mono
    (Nat.mul_le_mul_right _ (card_supp_le_of_mvpoly_poly_lem_30 hP.1)) le_rfl le_rfl).polynomial_rings_prop_of_finrank_lem
  rw [← supp_coeff_mem_of_mvpoly_poly_lem_34] at hsum
  have h := hG.1
  have c1 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have c2 : 2 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have hg : g ≤ G^[2] g := h.core_arithmetic_le_lem_262 2 g
  have hK : (g + 1) ^ 2 ≤ G^[4] g := h.artin_galois_le_of_nat_deg_lem (h.log_le_lem_14 hg c1) (h.up c2 (by norm_num))
  have h_le_hyp_4416 : ((g + 1) ^ 2) ^ g ≤ G^[5] g := h.artin_galois_le_of_nat_deg_lem hK (h.up hg (by norm_num))
  have hA : (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) ≤ G^[7] g :=
    h.tensor_liouville_le_lem_8 (h.up hK (by norm_num)) (h.tensor_liouville_le_lem_8 h_le_hyp_4416 h_le_hyp_4416)
  have hgg : g * g + g * g ≤ G^[4] g := h.log_le_lem_14 (h.tensor_liouville_le_lem_8 hg hg) (h.tensor_liouville_le_lem_8 hg hg)
  have hB : g + (g * g + g * g) + 1 ≤ G^[6] g :=
    h.log_le_lem_14 (h.log_le_lem_14 (h.up hg (by norm_num)) hgg) (h.up c1 (by norm_num))
  have hX := hG.le (h.tensor_liouville_le_lem_8 hA (h.up hB (by norm_num))) (by norm_num : 8 ≤ 99)
  have h_ne_zero_hyp_1938 : 0 < (g + 1) ^ 2 * (((g + 1) ^ 2) ^ g * ((g + 1) ^ 2) ^ g) := by positivity
  refine ⟨hsum.1.trans (le_trans ?_ hX), fun m => (hsum.2 m).trans ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ h_ne_zero_hyp_1938)
  · exact_mod_cast hX

end Corollaries.AbelianHeightsNs156
