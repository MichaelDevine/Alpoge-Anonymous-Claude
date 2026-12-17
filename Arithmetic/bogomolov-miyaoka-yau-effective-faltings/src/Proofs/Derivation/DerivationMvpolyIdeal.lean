import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyFinsetEval2
import Proofs.MvPolynomial.MvpolyRingHomComplexEq5

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open MvpolyFinsetNs9 MvpolyRingHomNs3

namespace DerivationMvpolyNs3

abbrev auxDef_12192 : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev AuxNs93 : Type := MvPolynomial auxDef_12192 ℤ

def auxDef_11781 (i : Fin 3) : Fin 3 → AuxNs93 := fun j => if j = i then 1 else X (Sum.inl j)

def finsetSumDef_131 (δ : ℕ) : AuxNs781 AuxNs93 :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def mvpolyIdealDef_35 (i : Fin 3) (δ : ℕ) : Ideal AuxNs93 :=
  Ideal.span (insert (eval (auxDef_11781 i) (finsetSumDef_131 δ))
    (Set.range fun j => eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ))))

def specialize {R : Type} [CommRing R] (G : AuxNs781 R) (x : Fin 3 → R) : AuxNs93 →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem finset_iff_lem_7 {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem finset_coeff_eq_lem {R : Type} [CommRing R] {δ : ℕ} {P : AuxNs781 R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [finset_iff_lem_7]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem eq_of_ring_hom_coeff_lem_2 {R : Type} [CommRing R] {δ : ℕ} (φ : AuxNs93 →+* R) {P : AuxNs781 R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (finsetSumDef_131 δ) = P := by
  conv_rhs => rw [← finset_coeff_eq_lem hP]
  simp only [finsetSumDef_131, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (finset_iff_lem_7.mp hm)]

private theorem coeff_eq_lem_46 {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (finsetSumDef_131 δ).coeff m = X (Sum.inr m) := by
  classical
  rw [finsetSumDef_131, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [finset_iff_lem_7.mpr hm]

private theorem eval_eq_of_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : AuxNs781 R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem aux_eq_lem_10625 {R : Type} [CommRing R] {δ : ℕ} {G : AuxNs781 R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (finsetSumDef_131 δ) = G :=
  eq_of_ring_hom_coeff_lem_2 _ hG fun m _ => by simp [specialize]

theorem eval_eq_lem_41 {R : Type} [CommRing R] {i : Fin 3} (G : AuxNs781 R) {x : Fin 3 → R}
    (hx : x i = 1) (p : AuxNs781 AuxNs93) :
    specialize G x (eval (auxDef_11781 i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ auxDef_11781 i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [auxDef_11781, hx]
    · simp [auxDef_11781, h, specialize]
  rw [eval_eq_of_ring_hom_lem_4, hc]

def aux_decl_191 (i : Fin 3) (δ : ℕ) : AuxNs93 →+* AuxNs93 :=
  eval₂Hom (Int.castRingHom AuxNs93) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i)).coeff m)

theorem aux_lem_28027 (δ : ℕ) : (finsetSumDef_131 δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (finset_iff_lem_7.mp hm)

theorem aux_eq_lem_13557 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (aux_decl_191 i δ) (finsetSumDef_131 δ) = finsetSumDef_131 δ - aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i) :=
  eq_of_ring_hom_coeff_lem_2 _ ((aux_lem_28027 δ).sub (of_mvpoly_lem_413 i _ _ hδ)) fun m hm => by
    simp [aux_decl_191, coeff_eq_lem_46 hm]

theorem aux_eq_lem_5939 (i j : Fin 3) (δ : ℕ) : aux_decl_191 i δ (auxDef_11781 i j) = auxDef_11781 i j := by
  by_cases h : j = i
  · simp [auxDef_11781, h]
  · simp only [auxDef_11781, h, ↓reduceIte, aux_decl_191, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem aux_eq_lem_15087 (i : Fin 3) (δ : ℕ) : aux_decl_191 i δ ∘ auxDef_11781 i = auxDef_11781 i := by
  funext j
  exact aux_eq_lem_5939 i j δ

private theorem coeff_mem_lem_9 (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i)).coeff m ∈ mvpolyIdealDef_35 i δ := by
  have aux_sym_1264 : ∀ p q : AuxNs781 AuxNs93, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [aux_sym_1769, aux_sym_1264, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem aux_mem_lem_1294 (i : Fin 3) (δ : ℕ) (p : AuxNs93) : p - aux_decl_191 i δ p ∈ mvpolyIdealDef_35 i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [aux_decl_191]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - aux_decl_191 i δ p * aux_decl_191 i δ (X v) =
      (p - aux_decl_191 i δ p) * X v + aux_decl_191 i δ p * (X v - aux_decl_191 i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [aux_decl_191]
    · simpa [aux_decl_191] using coeff_mem_lem_9 i δ m

theorem mvpoly_eval_lem_15 {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    aux_decl_191 i δ (eval (auxDef_11781 i) (pderiv j (pderiv k (finsetSumDef_131 δ)))) =
      eval (auxDef_11781 i) (pderiv j (pderiv k (finsetSumDef_131 δ))) := by
  rw [eval_eq_of_ring_hom_lem_4, aux_eq_lem_15087, ← pderiv_map, ← pderiv_map, aux_eq_lem_13557 i hδ, map_sub, map_sub,
    mvpoly_eq_zero_lem_43 δ _ _ hj hk, sub_zero]

theorem eq_zero_of_mvpoly_lem_6 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : mvpolyCoeffSumDef_32 δ Δ) : aux_decl_191 i δ (aux_sym_42 Δ (finsetSumDef_131 δ)) = 0 := by
  rw [← aux_eq_lem_5541, aux_eq_lem_13557 i hδ]
  have hp : auxDef_11781 i i = 1 := by simp [auxDef_11781]
  exact eq_zero_of_mvpoly_eval_lem_3 hΔ _ (auxDef_11781 i) i
    ((aux_lem_28027 δ).sub (of_mvpoly_lem_413 i _ _ hδ)) hp
    (eval_eq_zero_of_mvpoly_lem_11 δ _ hp) fun k hk => mvpoly_eval_eq_zero_lem_4 δ _ hp hk

private def auxDef_7191 (i : Fin 3) (δ : ℕ) : AuxNs781 ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem mvpoly_eval_ne_zero_lem_9 (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (auxDef_11781 i) (pderiv (i + 1) (pderiv (i + 1) (finsetSumDef_131 δ))) *
        eval (auxDef_11781 i) (pderiv (i + 2) (pderiv (i + 2) (finsetSumDef_131 δ))) -
      eval (auxDef_11781 i) (pderiv (i + 1) (pderiv (i + 2) (finsetSumDef_131 δ))) *
        eval (auxDef_11781 i) (pderiv (i + 2) (pderiv (i + 1) (finsetSumDef_131 δ))) ≠ 0 := by
  intro h
  let ψ : AuxNs93 →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (auxDef_7191 i δ).coeff m)
  have hT : (auxDef_7191 i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [auxDef_7191]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have aux_sym_5060 : map ψ (finsetSumDef_131 δ) = auxDef_7191 i δ := eq_of_ring_hom_coeff_lem_2 ψ hT fun m _ => by simp [ψ]
  have aux_sym_2202 : ψ ∘ auxDef_11781 i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [auxDef_11781, hj]
    · simp [auxDef_11781, hj, ψ]
  have key : ∀ j k, ψ (eval (auxDef_11781 i) (pderiv j (pderiv k (finsetSumDef_131 δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (auxDef_7191 i δ))) := by
    intro j k
    rw [eval_eq_of_ring_hom_lem_4, aux_sym_2202, ← pderiv_map, ← pderiv_map, aux_sym_5060]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [auxDef_7191, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem mvpoly_finset_eq_lem_3 {i : Fin 3} {δ : ℕ} {p : AuxNs93} (hp : p ∈ mvpolyIdealDef_35 i δ) :
    ∃ (a : AuxNs93) (b : Fin 3 → AuxNs93), p = eval (auxDef_11781 i) (finsetSumDef_131 δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : auxDef_11781 i i = 1 := by simp [auxDef_11781]
  have euler : eval (auxDef_11781 i) (pderiv i (finsetSumDef_131 δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      auxDef_11781 i j * eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) = δ * eval (auxDef_11781 i) (finsetSumDef_131 δ) := by
    have e := congrArg (eval (auxDef_11781 i)) (aux_lem_28027 δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * auxDef_11781 i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) *
      (c j - c i * auxDef_11781 i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), auxDef_11781 i j * eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end DerivationMvpolyNs3

end aux_sym_5167.aux_sym_7962.AuxNs1513
