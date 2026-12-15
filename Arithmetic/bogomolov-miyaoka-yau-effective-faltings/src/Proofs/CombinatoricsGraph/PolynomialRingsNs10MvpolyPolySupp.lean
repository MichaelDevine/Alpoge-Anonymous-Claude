module
public import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930
public import Proofs.PolynomialRings.ExplicitInequalitiesSuppCoeffMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem mvpoly_poly_supp_le_lem_70 {σ : Type} (P : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (-P) = IsMvpolyPolySuppLePred22 P := by
  simp [IsMvpolyPolySuppLePred22, support_neg]

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_74 {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (u • P) = IsMvpolyPolySuppLePred22 P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, mvpoly_poly_supp_le_lem_70]

private theorem prod_le_of_mvpoly_poly_lem_28 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, IsMvpolyPolySuppLePred22 (f i) ≤ B) : IsMvpolyPolySuppLePred22 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (supp_coeff_sum_le_lem_14 σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_52 {τ : Type} (P : MvPolynomial τ ℤ) :
    IsMvpolyPolySuppLePred22 (rename (Option.some : τ → Option τ) P) = IsMvpolyPolySuppLePred22 P := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem poly_eq_of_mvpoly_lem_22 {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coeff_le_of_mvpoly_poly_lem_58 {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    IsMvpolyPolySuppLePred22 ((optionEquivLeft ℤ τ P).coeff k) ≤ IsMvpolyPolySuppLePred22 P := by
  classical
  unfold IsMvpolyPolySuppLePred22
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem mvpoly_poly_tot_deg_le_lem_38 {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : Bounded2 s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      IsMvpolyPolySuppLePred22 ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have matrix_linear_le_lem_796 : IsMvpolyPolySuppLePred22 (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (supp_coeff_sum_mem_lem_12 (Finsupp.single none 1) 1).le
    · simp [IsMvpolyPolySuppLePred22]
  have IsPolyCoeffNatDegLePred6 : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (IsPolyCoeffNatDegLePred6.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans ?_
    change IsMvpolyPolySuppLePred22 _ + IsMvpolyPolySuppLePred22 _ ≤ _
    rw [mvpoly_poly_supp_le_lem_70, combinatorics_graph_eq_of_mvpoly_poly_lem_52, pow_succ]
    have h2 : IsMvpolyPolySuppLePred22 P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem det_card_le_of_mvpoly_poly_lem_4 {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ IsMvpolyPolySuppLePred22 (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      IsMvpolyPolySuppLePred22 A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (supp_coeff_le_of_mvpoly_poly_lem_32 _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, IsMvpolyPolySuppLePred22 (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [combinatorics_graph_eq_of_mvpoly_poly_lem_74]
          exact prod_le_of_mvpoly_poly_lem_28 _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem exp_le_lem_332 (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem combinatorics_graph_eq_lem_4006 : MvpolyPolyMatrixStruct34 := by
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
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ IsMvpolyPolySuppLePred22 (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, poly_eq_of_mvpoly_lem_22]
      split_ifs <;> simp
    rw [h]
    exact mvpoly_poly_tot_deg_le_lem_38 s (i = j) (M i j) (hM i j)
  obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := det_card_le_of_mvpoly_poly_lem_4 A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (IsPolyCoeffNatDegLePred6.trans (by nlinarith))
  · rw [hA]
    exact (coeff_le_of_mvpoly_poly_lem_58 _ _).trans (hnorm.trans (exp_le_lem_332 N s))

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
