import Proofs.CombinatoricsGraph.CombinatoricsGraphNs494CardDegLe

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs828

open CombinatoricsGraphNs494

private structure MvpolyPolyStruct38 {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  prop_fld_1420 : ∀ x y, ν (x * y) ≤ ν x * ν y

private def IsSuppCoeffSumLePred {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section ArtinGaloisNs1996

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem sum_le_lem_68 (hν : MvpolyPolyStruct38 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem prod_le_lem_260 (hν : MvpolyPolyStruct38 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.prop_fld_1420 s f

private theorem coeff_sum_mem_of_mvpoly_poly_lem_60 (hν : MvpolyPolyStruct38 ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    IsSuppCoeffSumLePred ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold IsSuppCoeffSumLePred
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem combinatorics_graph_eq_lem_5470 (hν : MvpolyPolyStruct38 ν) (s : σ →₀ ℕ) (c : R) :
    IsSuppCoeffSumLePred ν (monomial s c) = ν c := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_60 hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_le_of_mvpoly_poly_lem_4 (hν : MvpolyPolyStruct38 ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ IsSuppCoeffSumLePred ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem mvpoly_poly_eq_zero_lem_258 :
    IsSuppCoeffSumLePred ν (0 : MvPolynomial σ R) = 0 := by
  simp [IsSuppCoeffSumLePred]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_8 [DecidableEq σ] (hν : MvpolyPolyStruct38 ν)
    (p q : MvPolynomial σ R) :
    IsSuppCoeffSumLePred ν (p + q) ≤ IsSuppCoeffSumLePred ν p + IsSuppCoeffSumLePred ν q := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_60 hν support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_60 hν (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_60 hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem combinatorics_graph_prop_lem_1096 [DecidableEq σ] (hν : MvpolyPolyStruct38 ν) :
    MvpolyPolyStruct38 (IsSuppCoeffSumLePred (σ := σ) ν) where
  map_zero := mvpoly_poly_eq_zero_lem_258
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      combinatorics_graph_eq_lem_5470 hν, hν.map_one]
  map_neg p := by
    simp only [IsSuppCoeffSumLePred, support_neg, coeff_neg, hν.map_neg]
  map_add_le := combinatorics_graph_le_of_mvpoly_poly_lem_8 hν
  prop_fld_1420 p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (IsSuppCoeffSumLePred ν) (mvpoly_poly_eq_zero_lem_258).le
        (combinatorics_graph_le_of_mvpoly_poly_lem_8 hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, IsSuppCoeffSumLePred ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          IsSuppCoeffSumLePred ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [combinatorics_graph_eq_lem_5470 hν]
          exact hν.prop_fld_1420 _ _
      _ = IsSuppCoeffSumLePred ν p * IsSuppCoeffSumLePred ν q := by
        rw [IsSuppCoeffSumLePred, IsSuppCoeffSumLePred, Finset.sum_mul_sum]

private theorem combinatorics_graph_prop_lem_1070 : MvpolyPolyStruct38 Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  prop_fld_1420 x y := (Int.natAbs_mul x y).le

private theorem det_card_le_of_matrix_lem_44 {n : Type*} [Fintype n] [DecidableEq n] (hν : MvpolyPolyStruct38 ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (sum_le_lem_68 hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ h_step_hyp_22570 : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (prod_le_lem_260 hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end ArtinGaloisNs1996

private theorem combinatorics_graph_prop_lem_1216 :
    MvpolyPolyStruct38 (IsSuppCoeffSumLePred (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  combinatorics_graph_prop_lem_1096 combinatorics_graph_prop_lem_1070

private theorem combinatorics_graph_prop_lem_1622 :
    MvpolyPolyStruct38 (IsSuppCoeffSumLePred (σ := Fin 3) (IsSuppCoeffSumLePred (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  combinatorics_graph_prop_lem_1096 combinatorics_graph_prop_lem_1216

private theorem deriv_card_le_lem (δ : ℕ) (i : Fin 3) :
    IsSuppCoeffSumLePred (IsSuppCoeffSumLePred Int.natAbs) (pderiv i (mvpolyPolySumDef_76 δ)) ≤ (IsCardDegLePred δ).card * δ := by
  rw [mvpolyPolySumDef_76, map_sum]
  refine (sum_le_lem_68 combinatorics_graph_prop_lem_1622 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, combinatorics_graph_eq_lem_5470 combinatorics_graph_prop_lem_1216, one_mul]
  refine (combinatorics_graph_prop_lem_1216.prop_fld_1420 _ _).trans ?_
  have h1 : IsSuppCoeffSumLePred Int.natAbs (X μ) = 1 := by
    rw [X, combinatorics_graph_eq_lem_5470 combinatorics_graph_prop_lem_1070]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, combinatorics_graph_eq_lem_5470 combinatorics_graph_prop_lem_1070, Int.natAbs_natCast]
  exact h3

private theorem card_le_of_mvpoly_poly_lem_50 (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    IsSuppCoeffSumLePred (IsSuppCoeffSumLePred Int.natAbs) (matrix_linear_prop_lem_1608 n α F j) ≤ (IsCardDegLePred n).card * IsSuppCoeffSumLePred (IsSuppCoeffSumLePred Int.natAbs) F := by
  unfold matrix_linear_prop_lem_1608
  refine (sum_le_lem_68 combinatorics_graph_prop_lem_1622 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [combinatorics_graph_eq_lem_5470 combinatorics_graph_prop_lem_1216]
    exact coeff_le_of_mvpoly_poly_lem_4 combinatorics_graph_prop_lem_1216 F μ
  · rw [combinatorics_graph_prop_lem_1622.map_zero]
    exact Nat.zero_le _

private def IsCardLePred80 (δ : ℕ) : ℕ :=
  (IsCardDegLePred δ).card * δ +
    6 * ((IsCardDegLePred (δ - 1)).card * ((IsCardDegLePred δ).card * δ)) ^ 3

private theorem combinatorics_graph_le_lem_1126 (δ : ℕ) (r : CombinatoricsGraphStruct24 δ) :
    IsSuppCoeffSumLePred (IsSuppCoeffSumLePred Int.natAbs) (matrixMvpolyPolyDef_14 δ (mvpolyPolySumDef_76 δ) r) ≤ IsCardLePred80 δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [matrixMvpolyPolyDef_14]
    refine (combinatorics_graph_prop_lem_1622.prop_fld_1420 _ _).trans ?_
    rw [combinatorics_graph_eq_lem_5470 combinatorics_graph_prop_lem_1216, combinatorics_graph_prop_lem_1216.map_one,
      one_mul]
    exact (deriv_card_le_lem δ i).trans (Nat.le_add_right _ _)
  · simp only [matrixMvpolyPolyDef_14]
    refine (det_card_le_of_matrix_lem_44 combinatorics_graph_prop_lem_1622 _
      (E := (IsCardDegLePred (δ - 1)).card * ((IsCardDegLePred δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (card_le_of_mvpoly_poly_lem_50 _ _ _ _).trans
        (Nat.mul_le_mul_left _ (deriv_card_le_lem δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem supp_coeff_sum_le_lem_4 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (mvpolyPolyDetDef_16 δ).support, ((mvpolyPolyDetDef_16 δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have diff_det_eq_of_matrix_lem_6 : IsSuppCoeffSumLePred Int.natAbs (mvpolyPolyDetDef_16 δ) ≤
      (Fintype.card (CombinatoricsGraphStruct36 δ)).factorial * IsCardLePred80 δ ^ Fintype.card (CombinatoricsGraphStruct36 δ) := by
    refine det_card_le_of_matrix_lem_44 combinatorics_graph_prop_lem_1216 _ fun c γ => ?_
    exact (coeff_le_of_mvpoly_poly_lem_4 combinatorics_graph_prop_lem_1216 _ γ.1).trans
      (combinatorics_graph_le_lem_1126 δ _)
  refine diff_det_eq_of_matrix_lem_6.trans ?_
  have hN : Fintype.card (CombinatoricsGraphStruct36 δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, card_le_lem_708, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (IsCardDegLePred n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [card_le_lem_708]
    exact Nat.choose_le_two_pow _ _
  have hA : (IsCardDegLePred δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (IsCardDegLePred δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (IsCardDegLePred (δ - 1)).card * ((IsCardDegLePred δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (deriv_coeff_nat_deg_le_lem_6 _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : IsCardLePred80 δ ≤ 2 ^ (9 * δ + 12) := by
    unfold IsCardLePred80
    have h3 : ((IsCardDegLePred (δ - 1)).card * ((IsCardDegLePred δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := deriv_coeff_nat_deg_le_lem_6 _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have h_dvd_hyp_98 : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (deriv_coeff_nat_deg_le_lem_6 _ _ (by omega))
  have val_fld_5996 : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have h_step_hyp_62672 : N * IsCardLePred80 δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have matrix_linear_eq_lem_5150 : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * IsCardLePred80 δ ^ N ≤ N ^ N * IsCardLePred80 δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * IsCardLePred80 δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left h_step_hyp_62672 N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := deriv_coeff_nat_deg_le_lem_6 _ _ ((Nat.mul_le_mul_left _ val_fld_5996).trans matrix_linear_eq_lem_5150)

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs828
