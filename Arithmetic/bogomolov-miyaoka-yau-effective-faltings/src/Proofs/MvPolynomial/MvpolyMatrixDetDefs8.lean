import Proofs.MvPolynomial.MvpolyMatrixDet142

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs37

open MvpolyMatrixNs22

private structure AuxStruct57 {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  fld_1801 : ∀ x y, ν (x * y) ≤ ν x * ν y

private def mvpolyCoeffSumDef_11 {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section AuxNs4317

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem sum_le_of_finset_lem_6 (hν : AuxStruct57 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem prod_le_of_finset_lem_32 (hν : AuxStruct57 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.fld_1801 s f

private theorem coeff_sum_eq_of_mvpoly_lem_67 (hν : AuxStruct57 ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    mvpolyCoeffSumDef_11 ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold mvpolyCoeffSumDef_11
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem aux_eq_lem_14293 (hν : AuxStruct57 ν) (s : σ →₀ ℕ) (c : R) :
    mvpolyCoeffSumDef_11 ν (monomial s c) = ν c := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_67 hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_le_of_mvpoly_lem_5 (hν : AuxStruct57 ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ mvpolyCoeffSumDef_11 ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem mvpoly_eq_zero_lem_67 :
    mvpolyCoeffSumDef_11 ν (0 : MvPolynomial σ R) = 0 := by
  simp [mvpolyCoeffSumDef_11]

private theorem le_of_mvpoly_lem_39 [DecidableEq σ] (hν : AuxStruct57 ν)
    (p q : MvPolynomial σ R) :
    mvpolyCoeffSumDef_11 ν (p + q) ≤ mvpolyCoeffSumDef_11 ν p + mvpolyCoeffSumDef_11 ν q := by
  rw [coeff_sum_eq_of_mvpoly_lem_67 hν support_add,
    coeff_sum_eq_of_mvpoly_lem_67 hν (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_eq_of_mvpoly_lem_67 hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem aux_lem_22894 [DecidableEq σ] (hν : AuxStruct57 ν) :
    AuxStruct57 (mvpolyCoeffSumDef_11 (σ := σ) ν) where
  map_zero := mvpoly_eq_zero_lem_67
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      aux_eq_lem_14293 hν, hν.map_one]
  map_neg p := by
    simp only [mvpolyCoeffSumDef_11, support_neg, coeff_neg, hν.map_neg]
  map_add_le := le_of_mvpoly_lem_39 hν
  fld_1801 p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (mvpolyCoeffSumDef_11 ν) (mvpoly_eq_zero_lem_67).le
        (le_of_mvpoly_lem_39 hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, mvpolyCoeffSumDef_11 ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          mvpolyCoeffSumDef_11 ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [aux_eq_lem_14293 hν]
          exact hν.fld_1801 _ _
      _ = mvpolyCoeffSumDef_11 ν p * mvpolyCoeffSumDef_11 ν q := by
        rw [mvpolyCoeffSumDef_11, mvpolyCoeffSumDef_11, Finset.sum_mul_sum]

private theorem aux_lem_22139 : AuxStruct57 Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  fld_1801 x y := (Int.natAbs_mul x y).le

private theorem det_card_le_of_matrix_lem_14 {n : Type*} [Fintype n] [DecidableEq n] (hν : AuxStruct57 ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (sum_le_of_finset_lem_6 hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ h_step_19962 : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (prod_le_of_finset_lem_32 hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end AuxNs4317

private theorem aux_lem_25475 :
    AuxStruct57 (mvpolyCoeffSumDef_11 (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  aux_lem_22894 aux_lem_22139

private theorem aux_lem_32764 :
    AuxStruct57 (mvpolyCoeffSumDef_11 (σ := Fin 3) (mvpolyCoeffSumDef_11 (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  aux_lem_22894 aux_lem_25475

private theorem mvpoly_card_le_lem_17 (δ : ℕ) (i : Fin 3) :
    mvpolyCoeffSumDef_11 (mvpolyCoeffSumDef_11 Int.natAbs) (pderiv i (mvpolySumDef_38 δ)) ≤ (finsetDef_264 δ).card * δ := by
  rw [mvpolySumDef_38, map_sum]
  refine (sum_le_of_finset_lem_6 aux_lem_32764 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, aux_eq_lem_14293 aux_lem_25475, one_mul]
  refine (aux_lem_25475.fld_1801 _ _).trans ?_
  have h1 : mvpolyCoeffSumDef_11 Int.natAbs (X μ) = 1 := by
    rw [X, aux_eq_lem_14293 aux_lem_22139]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, aux_eq_lem_14293 aux_lem_22139, Int.natAbs_natCast]
  exact h3

private theorem card_le_of_mvpoly_lem_20 (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    mvpolyCoeffSumDef_11 (mvpolyCoeffSumDef_11 Int.natAbs) (aux_decl_810 n α F j) ≤ (finsetDef_264 n).card * mvpolyCoeffSumDef_11 (mvpolyCoeffSumDef_11 Int.natAbs) F := by
  unfold aux_decl_810
  refine (sum_le_of_finset_lem_6 aux_lem_32764 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [aux_eq_lem_14293 aux_lem_25475]
    exact coeff_le_of_mvpoly_lem_5 aux_lem_25475 F μ
  · rw [aux_lem_32764.map_zero]
    exact Nat.zero_le _

private def auxDef_9164 (δ : ℕ) : ℕ :=
  (finsetDef_264 δ).card * δ +
    6 * ((finsetDef_264 (δ - 1)).card * ((finsetDef_264 δ).card * δ)) ^ 3

private theorem aux_le_lem_3958 (δ : ℕ) (r : auxDef_7774 δ) :
    mvpolyCoeffSumDef_11 (mvpolyCoeffSumDef_11 Int.natAbs) (mvpolyDetDef_7 δ (mvpolySumDef_38 δ) r) ≤ auxDef_9164 δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [mvpolyDetDef_7]
    refine (aux_lem_32764.fld_1801 _ _).trans ?_
    rw [aux_eq_lem_14293 aux_lem_25475, aux_lem_25475.map_one,
      one_mul]
    exact (mvpoly_card_le_lem_17 δ i).trans (Nat.le_add_right _ _)
  · simp only [mvpolyDetDef_7]
    refine (det_card_le_of_matrix_lem_14 aux_lem_32764 _
      (E := (finsetDef_264 (δ - 1)).card * ((finsetDef_264 δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (card_le_of_mvpoly_lem_20 _ _ _ _).trans
        (Nat.mul_le_mul_left _ (mvpoly_card_le_lem_17 δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem coeff_sum_le_lem_4 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (mvpolyDetDef_4 δ).support, ((mvpolyDetDef_4 δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have aux_sym_6395 : mvpolyCoeffSumDef_11 Int.natAbs (mvpolyDetDef_4 δ) ≤
      (Fintype.card (auxDef_11790 δ)).factorial * auxDef_9164 δ ^ Fintype.card (auxDef_11790 δ) := by
    refine det_card_le_of_matrix_lem_14 aux_lem_25475 _ fun c γ => ?_
    exact (coeff_le_of_mvpoly_lem_5 aux_lem_25475 _ γ.1).trans
      (aux_le_lem_3958 δ _)
  refine aux_sym_6395.trans ?_
  have hN : Fintype.card (auxDef_11790 δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, card_eq_lem_119, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (finsetDef_264 n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [card_eq_lem_119]
    exact Nat.choose_le_two_pow _ _
  have hA : (finsetDef_264 δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (finsetDef_264 δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (finsetDef_264 (δ - 1)).card * ((finsetDef_264 δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (aux_sym_5406 _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : auxDef_9164 δ ≤ 2 ^ (9 * δ + 12) := by
    unfold auxDef_9164
    have h3 : ((finsetDef_264 (δ - 1)).card * ((finsetDef_264 δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := aux_sym_5406 _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have h_step_21241 : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (aux_sym_5406 _ _ (by omega))
  have aux_sym_9796 : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have h_step_55487 : N * auxDef_9164 δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have aux_sym_4200 : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * auxDef_9164 δ ^ N ≤ N ^ N * auxDef_9164 δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * auxDef_9164 δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left h_step_55487 N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := aux_sym_5406 _ _ ((Nat.mul_le_mul_left _ aux_sym_9796).trans aux_sym_4200)

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs37
