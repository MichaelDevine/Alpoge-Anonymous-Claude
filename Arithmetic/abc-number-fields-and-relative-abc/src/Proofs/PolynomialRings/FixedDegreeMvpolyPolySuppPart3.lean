import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V
open Arithmetic2.V.EffectiveForm (Bounded2)

section PolynomialRingsNs1824
variable {γ ι ω : Type}

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_mem_of_mvpoly_poly_lem_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : IsMvpolyPolySuppLePred22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (support_add (p := P) (q := Q)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem mvpoly_poly_supp_le_lem_102 {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    IsMvpolyPolySuppLePred22 (monomial m a) = a.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_of_mvpoly_poly_lem_34 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [IsMvpolyPolySuppLePred22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private def polynomialRingsDef_352 : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def polynomialRingsDef_70 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def polynomialRingsDef_872 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem polynomial_rings_eq_lem_5190 (s : γ ⊕ ι →₀ ℕ) :
    polynomialRingsDef_70 s + polynomialRingsDef_872 s = s.sum fun _ e => e := by
  unfold polynomialRingsDef_70 polynomialRingsDef_872
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def mvpolyPolyDef_490 (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain polynomialRingsDef_352 + Finsupp.single (.inl none) (K - polynomialRingsDef_70 s) +
    Finsupp.single (.inr (.inl none)) (K - polynomialRingsDef_872 s)

private def IsMvpolyPolySuppLePred16 (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (mvpolyPolyDef_490 ω K s) (P.coeff s)

private theorem polynomial_rings_eq_lem_1766 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    abelianHeightsDef_36 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [abelianHeightsDef_36, eval₂_monomial]

private theorem polynomial_rings_eq_lem_3420 {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ polynomialRingsDef_70 s * M ^ polynomialRingsDef_872 s := by
  unfold polynomialRingsDef_70 polynomialRingsDef_872 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_574 (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    abelianHeightsDef_36 c' x (IsMvpolyPolySuppLePred16 ω K P) = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t P := by
  have core_arithmetic_eq_lem_15176 : ∀ v, Sum.elim c' x (polynomialRingsDef_352 (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [polynomialRingsDef_352, hc, hx]
  have h_step_hyp_18768 : ∀ s ∈ P.support, abelianHeightsDef_36 c' x (monomial (mvpolyPolyDef_490 ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := polynomial_rings_eq_lem_5190 s
    have e1 : c' none ^ polynomialRingsDef_70 s * c' none ^ (K - polynomialRingsDef_70 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ polynomialRingsDef_872 s * x (.inl none) ^ (K - polynomialRingsDef_872 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [polynomial_rings_eq_lem_1766, polynomial_rings_eq_lem_1766, mvpolyPolyDef_490,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [core_arithmetic_eq_lem_15176, mul_pow, Finsupp.prod_mul, polynomial_rings_eq_lem_3420, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [IsMvpolyPolySuppLePred16, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_step_hyp_18768

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_136 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (IsMvpolyPolySuppLePred16 ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := polynomial_rings_eq_lem_5190 s
    rw [mvpolyPolyDef_490, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : IsMvpolyPolySuppLePred22 (IsMvpolyPolySuppLePred16 ω K P) ≤ IsMvpolyPolySuppLePred22 P :=
      (sum_le_of_mvpoly_poly_lem_34 _ _).trans_eq (by simp only [mvpoly_poly_supp_le_lem_102]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end PolynomialRingsNs1824

theorem mvpoly_poly_eq_lem_158 {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ)
    (hρ : ∀ i, Bounded2 K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, Bounded2 (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, abelianHeightsDef_36 c' x (ρ' i) = (c' none * x (.inl none)) ^ K * abelianHeightsDef_36 c t (ρ i) :=
  ⟨fun i => IsMvpolyPolySuppLePred16 ω K (ρ i), fun i => polynomial_rings_prop_of_mvpoly_poly_lem_136 K (hρ i),
    fun _ _ c' x c t hc hx i => polynomial_rings_eq_of_mvpoly_poly_lem_574 K (ρ i) (hρ i).1 c' x c t hc hx⟩

end Arithmetic2.FixedDegree
