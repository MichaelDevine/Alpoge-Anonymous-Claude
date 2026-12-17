module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private theorem finsupp_iff_lem_3 {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h aux_sym_6589 => (h aux_sym_6589).resolve_left aux_sym_6589, fun h aux_sym_6589 => .inr (h aux_sym_6589)⟩

private theorem aeval_eq_zero_of_mvpoly_lem_42 {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v aux_sym_6589 => ?_
      simp only [(finsupp_iff_lem_3 w s).mp hs v aux_sym_6589, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, aux_sym_6589, hwv⟩ := not_forall₂.mp (mt (finsupp_iff_lem_3 w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero aux_sym_6589 (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp aux_sym_6589)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem poly_eval_mem_lem (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η)
    (aux_sym_6589 : 𝒞.aux_sym_257 v = 0) : ∃ q : Polynomial ℤ, q.Monic ∧ q.eval₂ C (X v) ∈ 𝒞.I := by
  obtain t | y := v
  · simp [Cone.aux_sym_257] at aux_sym_6589
  obtain ⟨q, hq, hI⟩ := 𝒞.integral y
  refine ⟨q.map constantCoeff, hq.map _, ?_⟩
  have h := 𝒞.aux_sym_6678 _ hI 0
  rw [aeval_eq_zero_of_mvpoly_lem_42, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [show 𝒞.wt y = 0 by simpa [Cone.aux_sym_257] using aux_sym_6589]

section Reduction

variable {σ k : Type*} [CommRing k] (w : σ → ℕ) (q : σ → Polynomial ℤ)

private theorem mvpoly_eval_of_poly_lem_3 {v : σ} (aux_sym_6589 : w v = 0) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simpa [aux_sym_6589] using ((isWeightedHomogeneous_X k w v).pow i).C_mul (r.coeff i)

private theorem mvpoly_poly_le_lem_36 (v : σ) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).totalDegree ≤ r.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [C_mul_X_pow_eq_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  simpa [Nat.lt_succ_iff] using hi

private def mvpolyPolyEvalDef_11 (s : σ →₀ ℕ) : MvPolynomial σ k :=
  s.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem finsupp_lem_24 (s : σ →₀ ℕ) :
    (mvpolyPolyEvalDef_11 (k := k) w q s).IsWeightedHomogeneous w (Finsupp.weight w s) := by
  rw [Finsupp.weight_apply, mvpolyPolyEvalDef_11, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with aux_sym_6589
  · simpa [aux_sym_6589] using mvpoly_eval_of_poly_lem_3 w aux_sym_6589 _
  · exact (isWeightedHomogeneous_X k w v).pow _

private theorem mvpoly_poly_le_lem_34 [Fintype σ] (hq : ∀ v, (q v).Monic)
    (s : σ →₀ ℕ) :
    (mvpolyPolyEvalDef_11 (k := k) w q s).totalDegree ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ s.support, (if w v = 0 then
          ((Polynomial.X ^ s v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ s v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ s.support, (s v * w v + (q v).natDegree) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with aux_sym_6589
        · refine le_add_left ((mvpoly_poly_le_lem_36 v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hq v).map _)).trans
            (Polynomial.natDegree_map_le)
        · refine le_add_right ?_
          rw [X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero aux_sym_6589)
    _ ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem poly_eval_mem_of_mvpoly_lem {I : Ideal (MvPolynomial σ ℤ)} {v : σ}
    (hI : (q v).eval₂ C (X v) ∈ I) (e : ℕ) :
    X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) ∈
      I.map (map (Int.castRingHom k)) := by
  have h := congrArg (Polynomial.eval₂ C (X v : MvPolynomial σ k))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ e) ((q v).map (Int.castRingHom k)))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  have aux_sym_5060 : ((q v).map (Int.castRingHom k)).eval₂ C (X v) =
      map (Int.castRingHom k) ((q v).eval₂ C (X v)) := by
    rw [Polynomial.hom_eval₂, map_X, map_comp_C, Polynomial.eval₂_map]
  rw [show X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) =
      ((q v).map (Int.castRingHom k)).eval₂ C (X v) *
        (Polynomial.X ^ e /ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) by
    rw [← h]; ring, aux_sym_5060]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hI)

private theorem mem_of_mvpoly_ideal_lem_7 {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ∀ v, w v = 0 → (q v).eval₂ C (X v) ∈ I) (s : σ →₀ ℕ) :
    monomial s 1 - mvpolyPolyEvalDef_11 (k := k) w q s ∈ I.map (map (Int.castRingHom k)) := by
  rw [← Ideal.Quotient.eq, monomial_eq, C_1, one_mul, mvpolyPolyEvalDef_11, Finsupp.prod,
    Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with aux_sym_6589
  · exact Ideal.Quotient.eq.mpr (poly_eval_mem_of_mvpoly_lem q (hI v aux_sym_6589) _)
  · rfl

end Reduction

theorem aux_lem_10493 : mvpolyDef_203 := by
  classical
  intro 𝒞
  have key : ∀ v, ∃ q : Polynomial ℤ, q.Monic ∧ (𝒞.aux_sym_257 v = 0 → q.eval₂ C (X v) ∈ 𝒞.I) := by
    intro v
    by_cases aux_sym_6589 : 𝒞.aux_sym_257 v = 0
    · obtain ⟨q, hq, hI⟩ := poly_eval_mem_lem 𝒞 v aux_sym_6589
      exact ⟨q, hq, fun _ => hI⟩
    · exact ⟨1, Polynomial.monic_one, fun h => absurd h aux_sym_6589⟩
  choose q hq hI using key
  refine ⟨∑ v, (q v).natDegree, fun k _ d G hG => ?_⟩
  have hw : ∀ s ∈ G.support, Finsupp.weight 𝒞.aux_sym_257 s = d := fun s hs =>
    hG (mem_support_iff.mp hs)
  refine ⟨∑ s ∈ G.support, C (G.coeff s) * mvpolyPolyEvalDef_11 𝒞.aux_sym_257 q s, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    exact hw s hs ▸ (finsupp_lem_24 _ q s).C_mul _
  · refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw s hs]
    exact mvpoly_poly_le_lem_34 _ q hq s
  · have h : G - ∑ s ∈ G.support, C (G.coeff s) * mvpolyPolyEvalDef_11 𝒞.aux_sym_257 q s =
        ∑ s ∈ G.support, C (G.coeff s) * (monomial s 1 - mvpolyPolyEvalDef_11 𝒞.aux_sym_257 q s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, C_mul_monomial, mul_one,
        support_sum_monomial_coeff]
    rw [h]
    exact Ideal.sum_mem _ fun s _ =>
      Ideal.mul_mem_left _ _ (mem_of_mvpoly_ideal_lem_7 _ q hI s)

end aux_sym_5167.aux_sym_6953.AuxNs60
