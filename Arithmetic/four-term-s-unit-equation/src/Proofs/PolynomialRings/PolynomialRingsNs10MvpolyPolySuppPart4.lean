module

public import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace PolynomialRingsNs1306

def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    IsMvpolyPolySuppLePred22 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (P + Q) support_add, coeff_abs_mem_of_mvpoly_poly_lem_2 P Finset.subset_union_left,
    coeff_abs_mem_of_mvpoly_poly_lem_2 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem sum_le_of_mvpoly_poly_lem_34 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

theorem abs_le_lem_2406 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : IsMvpolyPolySuppLePred22 (monomial m r) ≤ r.natAbs := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 {σ : Type} (P Q : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans ?_
  rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact abs_le_lem_2406 _ _

theorem artin_galois_le_of_mvpoly_poly_lem_20 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : IsMvpolyPolySuppLePred22 (P ^ k) ≤ IsMvpolyPolySuppLePred22 P ^ k := by
  induction k with
  | zero =>
    have h := abs_le_lem_2406 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem combinatorics_graph_le_of_mvpoly_poly_lem_30 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (rename f P) ≤ IsMvpolyPolySuppLePred22 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact abs_le_lem_2406 _ _

def matrixDef_808 {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem witt_subspace_eq_of_mvpoly_poly_lem_398 {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (matrixDef_808 c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [matrixDef_808, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem poly_eq_of_mvpoly_lem_140 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_88 {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : matrixDef_808 c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [matrixDef_808, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    poly_eq_of_mvpoly_lem_140, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_868 {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : Bounded2 s c) (hW : PolynomialRingsNs1488 s W) : Bounded2 ((s + 2) ^ 2) (matrixDef_808 c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have h_abs_hyp_36 : ∀ k ∈ Finset.range (W.natDegree + 1),
        IsMvpolyPolySuppLePred22 (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : IsMvpolyPolySuppLePred22 (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact abs_le_lem_2406 _ _
      calc IsMvpolyPolySuppLePred22 (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ IsMvpolyPolySuppLePred22 (W.coeff k) * IsMvpolyPolySuppLePred22 c ^ k * 1 :=
            (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul ((combinatorics_graph_le_of_mvpoly_poly_lem_30 _ _).trans
              ((combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_left _ (artin_galois_le_of_mvpoly_poly_lem_20 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum h_abs_hyp_36)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc IsMvpolyPolySuppLePred22 (matrixDef_808 c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end PolynomialRingsNs1306

open PolynomialRingsNs1306 in
theorem polynomial_rings_ne_zero_lem_510 : PolynomialRingsNs1306 := by
  intro τ K _ y s c W x hc h_mem_hyp_4048 hW h_step_hyp_44912 witt_subspace_prop_of_mvpoly_poly_lem_138
  have hc0 : c ≠ 0 := fun h => h_mem_hyp_4048 (by rw [h, map_zero])
  exact ⟨matrixDef_808 c W, polynomial_rings_ne_zero_of_mvpoly_poly_lem_88 hc0 hW, polynomial_rings_prop_of_mvpoly_poly_lem_868 hc h_step_hyp_44912, by rw [witt_subspace_eq_of_mvpoly_poly_lem_398, witt_subspace_prop_of_mvpoly_poly_lem_138]⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
