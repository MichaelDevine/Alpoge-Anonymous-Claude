import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G

namespace ArtinGaloisCoreNs6

open MvPolynomial

variable {σ τ : Type}

theorem coeff_sum_mem_of_mvpoly_poly_lem_6 (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : mvpolyPolySuppDef_6 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold mvpolyPolySuppDef_6
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem polynomial_rings_le_of_mvpoly_poly_lem_184 (f g : MvPolynomial σ ℤ) : mvpolyPolySuppDef_6 (f + g) ≤ mvpolyPolySuppDef_6 f + mvpolyPolySuppDef_6 g := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_6 (f + g) (f.support ∪ g.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_6 f (f.support ∪ g.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_6 g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem sum_le_of_mvpoly_poly_lem_46 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_6 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_6]
  | insert a s convex_measure_prop_lem_1812 ih =>
    rw [Finset.sum_insert convex_measure_prop_lem_1812, Finset.sum_insert convex_measure_prop_lem_1812]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_184 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_le_lem_116 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_6 (monomial m c) = c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_6 _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem poly_le_lem_24 (f g : MvPolynomial σ ℤ) : mvpolyPolySuppDef_6 (f * g) ≤ mvpolyPolySuppDef_6 f * mvpolyPolySuppDef_6 g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_
  unfold mvpolyPolySuppDef_6
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [mvpoly_poly_supp_le_lem_116, Int.natAbs_mul]

theorem mvpoly_poly_le_lem_42 : mvpolyPolySuppDef_6 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, mvpoly_poly_supp_le_lem_116]
  rfl

theorem mvpoly_poly_le_lem_98 (c : ℤ) : mvpolyPolySuppDef_6 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, mvpoly_poly_supp_le_lem_116]

theorem abs_le_of_mvpoly_poly_lem_8 (f : MvPolynomial σ ℤ) (n : ℕ) : mvpolyPolySuppDef_6 (f ^ n) ≤ mvpolyPolySuppDef_6 f ^ n := by
  induction n with
  | zero => simpa using (mvpoly_poly_le_lem_42 (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (poly_le_lem_24 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_6 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_poly_le_lem_42 (σ := σ))
  | insert a s convex_measure_prop_lem_1812 ih =>
    rw [Finset.prod_insert convex_measure_prop_lem_1812, Finset.prod_insert convex_measure_prop_lem_1812]
    exact (poly_le_lem_24 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem polynomial_rings_eq_zero_lem_248 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem polynomial_rings_le_lem_846 (m n : σ →₀ ℕ) :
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

end ArtinGaloisCoreNs6

open MvPolynomial ArtinGaloisCoreNs6

theorem tot_deg_eq_lem_16 : MvpolyPolyTotDegStruct14 := by
  intro σ ι s f
  exact ⟨sum_le_of_mvpoly_poly_lem_46 s f, totalDegree_finsetSum s f⟩

theorem tot_deg_eq_lem_26 : MvpolyPolyTotDegStruct30 := by
  intro σ f g
  exact ⟨poly_le_lem_24 f g, totalDegree_mul f g⟩

theorem deriv_supp_coeff_mem_lem : MvpolyPolyDerivStruct20 := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_, ?_⟩
  · rw [show mvpolyPolySuppDef_6 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [mvpoly_poly_supp_le_lem_116, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((polynomial_rings_eq_zero_lem_248 m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((polynomial_rings_le_lem_846 m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem supp_coeff_sum_mem_lem_48 : MvpolyPolyTotDegStruct36 := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM val_fld_4140 => (sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_, fun IsPolyCoeffNatDegLePred6 => ?_⟩
  · rw [show mvpolyPolySuppDef_6 f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (poly_le_lem_24 _ _).trans ?_
    rw [mvpoly_poly_le_lem_98]
    refine Nat.mul_le_mul_left _ ?_
    calc mvpolyPolySuppDef_6 (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, mvpolyPolySuppDef_6 (lam i ^ m i) := prod_le_of_mvpoly_poly_lem_8 _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (abs_le_of_mvpoly_poly_lem_8 _ _).trans (Nat.pow_le_pow_left (val_fld_4140 i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (IsPolyCoeffNatDegLePred6 i))
      _ ≤ f.totalDegree := le_totalDegree hm

end AbelianHeightsNs446.G
