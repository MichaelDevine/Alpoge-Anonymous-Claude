module
public import Proofs.MvPolynomial.MvpolyPolyMatrix67
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs3439

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem eq_of_mvpoly_lem_107 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg]

private theorem eq_of_mvpoly_lem_243 {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (u • P) = mvpolyCoeffSumDef_22 P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, eq_of_mvpoly_lem_107]

private theorem prod_le_of_mvpoly_finset_lem_11 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, mvpolyCoeffSumDef_22 (f i) ≤ B) : mvpolyCoeffSumDef_22 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (aux_lem_21614 σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem option_eq_of_mvpoly_lem_2 {τ : Type} (P : MvPolynomial τ ℤ) :
    mvpolyCoeffSumDef_22 (rename (Option.some : τ → Option τ) P) = mvpolyCoeffSumDef_22 P := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem poly_eq_of_mvpoly_lem_4 {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coeff_le_of_mvpoly_option_lem_2 {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    mvpolyCoeffSumDef_22 ((optionEquivLeft ℤ τ P).coeff k) ≤ mvpolyCoeffSumDef_22 P := by
  classical
  unfold mvpolyCoeffSumDef_22
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem mvpoly_option_le_lem_2 {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : aux_sym_388 s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      mvpolyCoeffSumDef_22 ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have aux_sym_3753 : mvpolyCoeffSumDef_22 (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (coeff_sum_eq_lem_8 (Finsupp.single none 1) 1).le
    · simp [mvpolyCoeffSumDef_22]
  have aux_sym_8921 : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (aux_sym_8921.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (coeff_sum_le_of_mvpoly_lem_11 _ _).trans ?_
    change mvpolyCoeffSumDef_22 _ + mvpolyCoeffSumDef_22 _ ≤ _
    rw [eq_of_mvpoly_lem_107, option_eq_of_mvpoly_lem_2, pow_succ]
    have h2 : mvpolyCoeffSumDef_22 P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem mvpoly_det_le_of_matrix_lem_4 {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ mvpolyCoeffSumDef_22 (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      mvpolyCoeffSumDef_22 A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (coeff_sum_le_of_mvpoly_lem_5 _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, mvpolyCoeffSumDef_22 (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [eq_of_mvpoly_lem_243]
          exact prod_le_of_mvpoly_finset_lem_11 _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem aux_le_lem_5263 (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem aux_lem_21407 : mvpolyMatrixCardDef_7 := by
  intro τ ι _ _ M s hM
  set N := Fintype.card ι
  let A : Matrix ι ι (MvPolynomial (Option τ) ℤ) := fun i j => (optionEquivLeft ℤ τ).symm (Matrix.charmatrix M i j)
  have hA : M.charpoly = optionEquivLeft ℤ τ A.det := by
    have h : ((optionEquivLeft ℤ τ : MvPolynomial (Option τ) ℤ →+* Polynomial (MvPolynomial τ ℤ))).mapMatrix A =
        Matrix.charmatrix M := by
      ext i j : 1
      exact (optionEquivLeft ℤ τ).apply_symm_apply (Matrix.charmatrix M i j)
    rw [Matrix.charpoly, ← h, ← RingHom.map_det]
    rfl
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ mvpolyCoeffSumDef_22 (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, poly_eq_of_mvpoly_lem_4]
      split_ifs <;> simp
    rw [h]
    exact mvpoly_option_le_lem_2 s (i = j) (M i j) (hM i j)
  obtain ⟨aux_sym_8921, hnorm⟩ := mvpoly_det_le_of_matrix_lem_4 A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (aux_sym_8921.trans (by nlinarith))
  · rw [hA]
    exact (coeff_le_of_mvpoly_option_lem_2 _ _).trans (hnorm.trans (aux_le_lem_5263 N s))

end aux_sym_5167.V.aux_sym_7037.AuxNs32
