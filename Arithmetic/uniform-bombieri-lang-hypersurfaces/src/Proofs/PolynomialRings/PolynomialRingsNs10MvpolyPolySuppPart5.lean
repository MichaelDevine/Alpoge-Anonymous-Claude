module
public import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace PolynomialRingsNs930

def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  unfold IsMvpolyPolySuppLePred22
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem mvpoly_poly_supp_le_lem_102 {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : IsMvpolyPolySuppLePred22 (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [IsMvpolyPolySuppLePred22, hc]
  · simp [IsMvpolyPolySuppLePred22, support_monomial, hc]

theorem sum_le_of_mvpoly_poly_lem_34 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ S, F i) ≤ ∑ i ∈ S, IsMvpolyPolySuppLePred22 (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

theorem supp_sum_mem_of_mvpoly_poly_lem_2 {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : Bounded2 g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    Bounded2 g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = IsMvpolyPolySuppLePred22 (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, IsMvpolyPolySuppLePred22 (monomial (f s) (c s)) := sum_le_of_mvpoly_poly_lem_34 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [mvpoly_poly_supp_le_lem_102, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem supp_sum_ne_zero_of_mvpoly_poly_lem {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem supp_coeff_mem_of_mvpoly_poly_lem_156 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem polynomial_rings_eq_lem_5602 {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem polynomial_rings_eq_lem_5840 {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem matrix_linear_exists_of_submodule_lem_36 {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← polynomial_rings_eq_lem_5840, polynomial_rings_eq_lem_5602]

theorem polynomial_rings_eq_lem_1122 {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem schemes_curves_eq_lem_2196 {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← polynomial_rings_eq_lem_5602 s]
  rw [map_add, Finsupp.degree_single]

def IsPolynomialRingsLePred26 {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem polynomial_rings_eq_lem_3764 {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    IsPolynomialRingsLePred26 g (IsPolynomialRingsLePred26 g s) = s := by
  ext i
  cases i <;> simp [IsPolynomialRingsLePred26, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem deg_tot_deg_le_of_mvpoly_poly_lem_2 {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded2 g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem polynomial_rings_le_lem_160 {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : AlgOfSize g y a) : 1 ≤ g := by
  obtain ⟨H, h_ne_zero_hyp_280, hH, h_analytic_hyp_18⟩ := h
  by_contra hg
  have IsPolyCoeffNatDegLePred6 : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at IsPolyCoeffNatDegLePred6
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => h_ne_zero_hyp_280 (by rw [IsPolyCoeffNatDegLePred6, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = IsMvpolyPolySuppLePred22 H from rfl, IsPolyCoeffNatDegLePred6, C_apply,
      mvpoly_poly_supp_le_lem_102] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have h_le_hyp_15204 : (c : K) = 0 := by rw [IsPolyCoeffNatDegLePred6, aeval_C] at h_analytic_hyp_18; simpa using h_analytic_hyp_18
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at h_le_hyp_15204 <;> simp at h_le_hyp_15204

theorem polynomial_rings_prop_lem_546 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize g y a) :
    AlgOfSize g y (-a) := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, hH, h_analytic_hyp_18⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    supp_sum_ne_zero_of_mvpoly_poly_lem id _ h_ne_zero_hyp_280 hc (Set.injOn_id _),
    supp_sum_mem_of_mvpoly_poly_lem_2 id _ hH le_rfl hc fun s hs => deg_tot_deg_le_of_mvpoly_poly_lem_2 hH hs, ?_⟩
  refine Eq.trans ?_ h_analytic_hyp_18
  rw [supp_coeff_mem_of_mvpoly_poly_lem_156 _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [matrix_linear_exists_of_submodule_lem_36 (fun o : Option τ => o.elim (-a) y) s, matrix_linear_exists_of_submodule_lem_36 (fun o : Option τ => o.elim a y) s,
    polynomial_rings_eq_lem_1122 (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h_step_hyp_63322 : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * h_step_hyp_63322

theorem witt_subspace_prop_lem_806 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize g y a) :
    AlgOfSize (2 * g) y a⁻¹ := by
  classical
  have hg1 := polynomial_rings_le_lem_160 h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = IsMvpolyPolySuppLePred22 (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, mvpoly_poly_supp_le_lem_102]
    exact Nat.one_le_two_pow
  obtain ⟨H, h_ne_zero_hyp_280, hH, h_analytic_hyp_18⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← schemes_curves_eq_lem_2196]; exact deg_tot_deg_le_of_mvpoly_poly_lem_2 hH hs
  have hinj : Set.InjOn (IsPolynomialRingsLePred26 g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← polynomial_rings_eq_lem_3764 (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← polynomial_rings_eq_lem_3764 (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (IsPolynomialRingsLePred26 g s) (H.coeff s), supp_sum_ne_zero_of_mvpoly_poly_lem _ _ h_ne_zero_hyp_280 hc hinj,
    supp_sum_mem_of_mvpoly_poly_lem_2 _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [IsPolynomialRingsLePred26, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (IsPolynomialRingsLePred26 g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_156 _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [IsPolynomialRingsLePred26, polynomial_rings_eq_lem_5840, matrix_linear_exists_of_submodule_lem_36 (fun o : Option τ => o.elim a y) s,
      polynomial_rings_eq_lem_1122 (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have deriv_coeff_nat_deg_le_lem_6 : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h_step_hyp_41612 : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [deriv_coeff_nat_deg_le_lem_6, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * h_step_hyp_41612
  rw [h_analytic_hyp_18] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem combinatorics_graph_prop_lem_1190 {τ K : Type} [Field K] (y : τ → K) (i : τ) : AlgOfSize 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = IsMvpolyPolySuppLePred22 (X none - X (some i)) from rfl,
      hsplit]
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_102, mvpoly_poly_supp_le_lem_102]
    norm_num

theorem combinatorics_graph_prop_lem_1144 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = IsMvpolyPolySuppLePred22 (X none - C m) from rfl, hsplit]
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_102, mvpoly_poly_supp_le_lem_102, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end PolynomialRingsNs930

theorem polynomial_rings_eq_lem_2866 : PolynomialRingsNs930 := fun y g a =>
  ⟨fun h => ⟨PolynomialRingsNs930.polynomial_rings_prop_lem_546 y g a h, PolynomialRingsNs930.witt_subspace_prop_lem_806 y g a h⟩,
    PolynomialRingsNs930.combinatorics_graph_prop_lem_1190 y, fun m hm => PolynomialRingsNs930.combinatorics_graph_prop_lem_1144 y g m hm⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
