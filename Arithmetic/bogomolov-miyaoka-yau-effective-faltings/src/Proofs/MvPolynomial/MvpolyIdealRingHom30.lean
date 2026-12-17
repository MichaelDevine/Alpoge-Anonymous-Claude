import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyIdealFinsetEq6
import Proofs.MvPolynomial.MvpolyFinsetEval2
import Proofs.MvPolynomial.MvpolyRingHomComplexEq5
import Proofs.Derivation.DerivationMvpolyIdeal

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs140 MvpolyFinsetNs9 MvpolyRingHomNs3 DerivationMvpolyNs3

namespace MvpolyIdealNs3

abbrev aux_sym_4585 : Type := MvPolynomial (Option auxDef_12192) ℤ

def optionDef_47 (i : Fin 3) (δ : ℕ) : AuxNs781 aux_sym_4585 :=
  map (rename (some : auxDef_12192 → Option auxDef_12192)).toRingHom (finsetSumDef_131 δ - aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i))

def aux_sym_9359 (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → aux_sym_4585 :=
  fun j => rename some (auxDef_11781 i j) + X none * (u j : aux_sym_4585)

def aux_sym_864 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : AuxNs93 →+* aux_sym_4585 :=
  eval₂Hom (Int.castRingHom aux_sym_4585) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (aux_decl_191 i δ (X (Sum.inr m))) - (aux_sym_1769 i δ (optionDef_47 i δ) (aux_sym_9359 i u)).coeff m)

private lemma eval_eq_of_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeff_eq_lem_46 (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (finsetSumDef_131 δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [finsetSumDef_131, coeff_monomial]

private lemma coeff_eq_zero_of_mvpoly_lem_11 {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma aux_eq_lem_1057 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (aux_sym_864 i δ u : AuxNs93 → aux_sym_4585) ∘ auxDef_11781 i = fun j => rename some (auxDef_11781 i j) := by
  funext j
  by_cases h : j = i <;> simp [auxDef_11781, h, aux_sym_864]

private lemma aux_eq_lem_15582 {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : aux_sym_9359 i u i = 1 := by
  simp [aux_sym_9359, auxDef_11781, hu]

private lemma aux_eq_lem_360 (i : Fin 3) (u : Fin 3 → ℤ) :
    aux_sym_9359 i u = (fun j => rename some (auxDef_11781 i j)) + (X none : aux_sym_4585) • fun j => (u j : aux_sym_4585) := by
  funext j
  simp [aux_sym_9359]

private lemma eval_eq_zero_lem_7 (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (auxDef_11781 i j)) (optionDef_47 i δ) = 0 := by
  have h := eval_eq_of_ring_hom_lem_4 (rename (some : auxDef_12192 → Option auxDef_12192)).toRingHom (auxDef_11781 i)
    (finsetSumDef_131 δ - aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i))
  rw [eval_eq_zero_of_mvpoly_lem_11 δ (finsetSumDef_131 δ) (by simp [auxDef_11781]), map_zero] at h
  exact h.symm

private lemma mvpoly_eval_eq_zero_lem_6 {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (auxDef_11781 i j)) (pderiv k (optionDef_47 i δ)) = 0 := by
  have h := eval_eq_of_ring_hom_lem_4 (rename (some : auxDef_12192 → Option auxDef_12192)).toRingHom (auxDef_11781 i)
    (pderiv k (finsetSumDef_131 δ - aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i)))
  rw [mvpoly_eval_eq_zero_lem_4 δ (finsetSumDef_131 δ) (by simp [auxDef_11781]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma aux_lem_29825 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (optionDef_47 i δ).IsHomogeneous δ :=
  ((aux_lem_28027 δ).sub (of_mvpoly_lem_413 i _ _ hδ)).map _

theorem aux_lem_18104 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (aux_sym_864 i δ u) (finsetSumDef_131 δ) =
      optionDef_47 i δ - aux_sym_1769 i δ (optionDef_47 i δ) (aux_sym_9359 i u) := by
  ext m
  have hB : (optionDef_47 i δ).coeff m = rename some ((finsetSumDef_131 δ).coeff m -
      (aux_sym_1769 i δ (finsetSumDef_131 δ) (auxDef_11781 i)).coeff m) := by
    simp [optionDef_47, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeff_eq_lem_46]
  split_ifs with hm
  · simp [aux_sym_864, aux_decl_191]
  · rw [coeff_eq_zero_of_mvpoly_lem_11 (of_mvpoly_lem_413 _ _ _ hδ) hm,
      coeff_eq_zero_of_mvpoly_lem_11 (of_mvpoly_lem_413 _ _ _ hδ) hm]
    simp

theorem eq_zero_of_mvpoly_lem_25 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : mvpolyCoeffSumDef_32 δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : aux_sym_864 i δ u (aux_sym_42 Δ (finsetSumDef_131 δ)) = 0 := by
  rw [← aux_eq_lem_5541, aux_lem_18104 hδ]
  exact eq_zero_of_mvpoly_eval_lem_3 hΔ _ (aux_sym_9359 i u) i
    ((aux_lem_29825 i hδ).sub (of_mvpoly_lem_413 i _ _ hδ)) (aux_eq_lem_15582 hu)
    (eval_eq_zero_of_mvpoly_lem_11 δ _ (aux_eq_lem_15582 hu)) fun k hk => mvpoly_eval_eq_zero_lem_4 δ _ (aux_eq_lem_15582 hu) hk

private lemma ideal_eval_mem_lem_2 {i : Fin 3} (u : Fin 3 → ℤ) (p : AuxNs781 aux_sym_4585)
    (hp : eval (fun j => rename some (auxDef_11781 i j)) p = 0) :
    eval (aux_sym_9359 i u) p ∈ Ideal.span {(X none : aux_sym_4585)} := by
  have h := ideal_eval_mem_of_mvpoly_lem p (fun j => rename some (auxDef_11781 i j)) (fun j => (u j : aux_sym_4585)) (X none)
  rwa [← aux_eq_lem_360, hp, sub_zero] at h

theorem ideal_mem_lem_48 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : AuxNs93) :
    aux_sym_864 i δ u p - rename some (aux_decl_191 i δ p) ∈ Ideal.span {(X none : aux_sym_4585)} := by
  set J : Ideal aux_sym_4585 := Ideal.span {(X none : aux_sym_4585)}
  have hcoeff : ∀ m, (aux_sym_1769 i δ (optionDef_47 i δ) (aux_sym_9359 i u)).coeff m ∈ J := by
    intro m
    rw [aux_sym_1769, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (ideal_eval_mem_lem_2 u _ (eval_eq_zero_lem_7 i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (ideal_eval_mem_lem_2 u _ ?_))
    exact mvpoly_eval_eq_zero_lem_6 δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (aux_sym_864 i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : auxDef_12192 → Option auxDef_12192)).toRingHom).comp (aux_decl_191 i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [aux_sym_864, aux_decl_191]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [aux_sym_864, aux_decl_191] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem mvpoly_eval_eq_lem_28 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    aux_sym_864 i δ u (eval (auxDef_11781 i) (finsetSumDef_131 δ)) = - eval (aux_sym_9359 i u) (optionDef_47 i δ) +
      X none * ∑ j, (u j : aux_sym_4585) * eval (aux_sym_9359 i u) (pderiv j (optionDef_47 i δ)) := by
  rw [eval_eq_of_ring_hom_lem_4, aux_eq_lem_1057, aux_lem_18104 hδ, map_sub, eval_eq_zero_lem_7, mvpoly_finset_eq_lem_7,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (auxDef_11781 i i) = (1 : aux_sym_4585) := by simp [auxDef_11781]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (auxDef_11781 i j) - aux_sym_9359 i u j * 1 = -(X none * (u j : aux_sym_4585)) := by
    intro j; simp [aux_sym_9359]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mvpoly_eval_lem_7 {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    aux_sym_864 i δ u (eval (auxDef_11781 i) (pderiv k (finsetSumDef_131 δ))) =
      - eval (aux_sym_9359 i u) (pderiv k (optionDef_47 i δ)) := by
  rw [eval_eq_of_ring_hom_lem_4, aux_eq_lem_1057, ← pderiv_map, aux_lem_18104 hδ, map_sub, map_sub,
    mvpoly_eval_eq_zero_lem_6 δ hk, mvpoly_eval_eq_lem_3 δ _ _ _ hk]
  simp [auxDef_11781]

end MvpolyIdealNs3

end aux_sym_5167.aux_sym_7962.AuxNs1513
