import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G

namespace AuxNs4928

open MvPolynomial

variable {σ τ : Type}

theorem coeff_sum_eq_of_mvpoly_lem_12 (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : aux_sym_1060 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold aux_sym_1060
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem aux_le_lem_10031 (f g : MvPolynomial σ ℤ) : aux_sym_1060 (f + g) ≤ aux_sym_1060 f + aux_sym_1060 g := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_12 (f + g) (f.support ∪ g.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_12 f (f.support ∪ g.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_12 g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem sum_le_of_mvpoly_finset_lem_12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_sym_1060 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_1060 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_1060]
  | insert a s aux_sym_10975 ih =>
    rw [Finset.sum_insert aux_sym_10975, Finset.sum_insert aux_sym_10975]
    exact (aux_le_lem_10031 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_eq_lem_10134 (m : σ →₀ ℕ) (c : ℤ) : aux_sym_1060 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_12 _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem aux_le_lem_3409 (f g : MvPolynomial σ ℤ) : aux_sym_1060 (f * g) ≤ aux_sym_1060 f * aux_sym_1060 g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_
  unfold aux_sym_1060
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [aux_eq_lem_10134, Int.natAbs_mul]

theorem mvpoly_le_lem_54 : aux_sym_1060 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, aux_eq_lem_10134]
  rfl

theorem mvpoly_eq_lem_60 (c : ℤ) : aux_sym_1060 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, aux_eq_lem_10134]

theorem le_of_mvpoly_lem_127 (f : MvPolynomial σ ℤ) (n : ℕ) : aux_sym_1060 (f ^ n) ≤ aux_sym_1060 f ^ n := by
  induction n with
  | zero => simpa using (mvpoly_le_lem_54 (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_3409 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_sym_1060 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_1060 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_le_lem_54 (σ := σ))
  | insert a s aux_sym_10975 ih =>
    rw [Finset.prod_insert aux_sym_10975, Finset.prod_insert aux_sym_10975]
    exact (aux_le_lem_3409 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem sum_le_lem_198 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sum_le_lem_199 (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end AuxNs4928

open MvPolynomial AuxNs4928

theorem aux_lem_18040 : mvpolyFinsetSumDef_7 := by
  intro σ ι s f
  exact ⟨sum_le_of_mvpoly_finset_lem_12 s f, totalDegree_finsetSum s f⟩

theorem aux_lem_25414 : mvpolyDef_238 := by
  intro σ f g
  exact ⟨aux_le_lem_3409 f g, totalDegree_mul f g⟩

theorem aux_lem_11785 : mvpolyDef_145 := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_, ?_⟩
  · rw [show aux_sym_1060 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [aux_eq_lem_10134, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((sum_le_lem_198 m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sum_le_lem_199 m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem aux_lem_28126 : mvpolyDef_303 := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM aux_sym_6910 => (sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_, fun aux_sym_8921 => ?_⟩
  · rw [show aux_sym_1060 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (aux_le_lem_3409 _ _).trans ?_
    rw [mvpoly_eq_lem_60]
    refine Nat.mul_le_mul_left _ ?_
    calc aux_sym_1060 (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, aux_sym_1060 (lam i ^ m i) := prod_le_of_mvpoly_finset_lem_4 _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (le_of_mvpoly_lem_127 _ _).trans (Nat.pow_le_pow_left (aux_sym_6910 i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (aux_sym_8921 i))
      _ ≤ f.totalDegree := le_totalDegree hm

end aux_sym_8266.G
