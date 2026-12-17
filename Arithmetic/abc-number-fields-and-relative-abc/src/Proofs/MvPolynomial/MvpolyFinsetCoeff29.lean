import Proofs.WittVector.WittNumberFieldPlace23

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)

section aux_sym_8613
variable {γ ι ω : Type}

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_3 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem aux_lem_17249 {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m a) = a.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem sum_le_of_mvpoly_finset_lem_10 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private def aux_sym_2977 : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sumDef_15 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def aux_sym_7595 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem sum_eq_lem_636 (s : γ ⊕ ι →₀ ℕ) :
    sumDef_15 s + aux_sym_7595 s = s.sum fun _ e => e := by
  unfold sumDef_15 aux_sym_7595
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def finsuppOptionDef_3 (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain aux_sym_2977 + Finsupp.single (.inl none) (K - sumDef_15 s) +
    Finsupp.single (.inr (.inl none)) (K - aux_sym_7595 s)

private def aux_sym_5556 (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (finsuppOptionDef_3 ω K s) (P.coeff s)

private theorem prod_eq_lem_37 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    aux_sym_636 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [aux_sym_636, eval₂_monomial]

private theorem prod_lem_57 {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumDef_15 s * M ^ aux_sym_7595 s := by
  unfold sumDef_15 aux_sym_7595 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem eq_of_mvpoly_option_lem_11 (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    aux_sym_636 c' x (aux_sym_5556 ω K P) = (c' none * x (.inl none)) ^ K * aux_sym_636 c t P := by
  have aux_sym_6589 : ∀ v, Sum.elim c' x (aux_sym_2977 (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [aux_sym_2977, hc, hx]
  have h_step_16576 : ∀ s ∈ P.support, aux_sym_636 c' x (monomial (finsuppOptionDef_3 ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * aux_sym_636 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sum_eq_lem_636 s
    have e1 : c' none ^ sumDef_15 s * c' none ^ (K - sumDef_15 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ aux_sym_7595 s * x (.inl none) ^ (K - aux_sym_7595 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [prod_eq_lem_37, prod_eq_lem_37, finsuppOptionDef_3,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [aux_sym_6589, mul_pow, Finsupp.prod_mul, prod_lem_57, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [aux_sym_5556, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_step_16576

private theorem of_mvpoly_lem_50 (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : aux_sym_388 K P) :
    aux_sym_388 (2 * K) (aux_sym_5556 ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sum_eq_lem_636 s
    rw [finsuppOptionDef_3, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : mvpolyCoeffSumDef_22 (aux_sym_5556 ω K P) ≤ mvpolyCoeffSumDef_22 P :=
      (sum_le_of_mvpoly_finset_lem_10 _ _).trans_eq (by simp only [aux_lem_17249]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end aux_sym_8613

theorem mvpoly_option_eq_lem {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ)
    (hρ : ∀ i, aux_sym_388 K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, aux_sym_388 (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, aux_sym_636 c' x (ρ' i) = (c' none * x (.inl none)) ^ K * aux_sym_636 c t (ρ i) :=
  ⟨fun i => aux_sym_5556 ω K (ρ i), fun i => of_mvpoly_lem_50 K (hρ i),
    fun _ _ c' x c t hc hx i => eq_of_mvpoly_option_lem_11 K (ρ i) (hρ i).1 c' x c t hc hx⟩

end aux_sym_5167.AuxNs1036
