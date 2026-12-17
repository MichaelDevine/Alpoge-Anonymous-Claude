module

public import Proofs.MvPolynomial.MvpolyPolyMatrix67

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs3825

def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_finset_lem_3 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_22 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (P + Q) support_add, coeff_sum_eq_of_finset_lem_3 P Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_3 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_le_lem_10512 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : mvpolyCoeffSumDef_22 (monomial m r) ≤ r.natAbs := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem le_of_mvpoly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
  rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact aux_le_lem_10512 _ _

theorem le_of_mvpoly_lem_65 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyCoeffSumDef_22 (P ^ k) ≤ mvpolyCoeffSumDef_22 P ^ k := by
  induction k with
  | zero =>
    have h := aux_le_lem_10512 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem le_of_mvpoly_lem_68 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (rename f P) ≤ mvpolyCoeffSumDef_22 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact aux_le_lem_10512 _ _

def aux_sym_9348 {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem aeval_of_mvpoly_lem_84 {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (aux_sym_9348 c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [aux_sym_9348, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem poly_eq_of_mvpoly_lem_24 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem ne_zero_of_mvpoly_poly_lem_2 {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : aux_sym_9348 c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [aux_sym_9348, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    poly_eq_of_mvpoly_lem_24, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem of_mvpoly_poly_lem_93 {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : aux_sym_388 s c) (hW : AuxNs4315 s W) : aux_sym_388 ((s + 2) ^ 2) (aux_sym_9348 c W) := by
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
  · have h_step_12338 : ∀ k ∈ Finset.range (W.natDegree + 1),
        mvpolyCoeffSumDef_22 (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : mvpolyCoeffSumDef_22 (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact aux_le_lem_10512 _ _
      calc mvpolyCoeffSumDef_22 (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ mvpolyCoeffSumDef_22 (W.coeff k) * mvpolyCoeffSumDef_22 c ^ k * 1 :=
            (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul ((le_of_mvpoly_lem_68 _ _).trans
              ((le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ (le_of_mvpoly_lem_65 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum h_step_12338)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc mvpolyCoeffSumDef_22 (aux_sym_9348 c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end AuxNs3825

open AuxNs3825 in
theorem aux_lem_32809 : AuxNs3825 := by
  intro τ K _ y s c W x hc h_step_52055 hW h_step_39649 aux_sym_5102
  have hc0 : c ≠ 0 := fun h => h_step_52055 (by rw [h, map_zero])
  exact ⟨aux_sym_9348 c W, ne_zero_of_mvpoly_poly_lem_2 hc0 hW, of_mvpoly_poly_lem_93 hc h_step_39649, by rw [aeval_of_mvpoly_lem_84, aux_sym_5102]⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs32
