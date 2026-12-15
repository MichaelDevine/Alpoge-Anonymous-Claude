module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial

section Reduction

variable {σ k : Type*} [CommRing k] (w : σ → ℕ) (q : σ → Polynomial ℤ)

private theorem mvpoly_poly_weighted_homog_prop_lem_6 {v : σ} (core_arithmetic_eq_lem_15176 : w v = 0) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simpa [core_arithmetic_eq_lem_15176] using ((isWeightedHomogeneous_X k w v).pow i).C_mul (r.coeff i)

private theorem mvpoly_poly_nat_deg_le_lem_20 (v : σ) (r : Polynomial k) :
    (r.eval₂ C (X v) : MvPolynomial σ k).totalDegree ≤ r.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [C_mul_X_pow_eq_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  simpa [Nat.lt_succ_iff] using hi

private def IsMvpolyPolyEqZeroPred48 (m : σ →₀ ℕ) : MvPolynomial σ k :=
  m.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem witt_subspace_prop_lem_358 {u : σ → ℕ} (hu : ∀ v, w v = 0 → u v = 0)
    (m : σ →₀ ℕ) :
    (IsMvpolyPolyEqZeroPred48 (k := k) w q m).IsWeightedHomogeneous u (Finsupp.weight u m) := by
  rw [Finsupp.weight_apply, IsMvpolyPolyEqZeroPred48, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · simpa [hu v core_arithmetic_eq_lem_15176] using mvpoly_poly_weighted_homog_prop_lem_6 u (hu v core_arithmetic_eq_lem_15176) _
  · exact (isWeightedHomogeneous_X k u v).pow _

private theorem witt_subspace_prop_lem_474 {s : Finset σ}
    (hs : ∀ v, w v = 0 → v ∈ s ∧ (q v).Monic) (m : σ →₀ ℕ) :
    (IsMvpolyPolyEqZeroPred48 (k := k) w q m).totalDegree ≤
      Finsupp.weight w m + ∑ v ∈ s, (q v).natDegree := by
  classical
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ m.support, (if w v = 0 then
          ((Polynomial.X ^ m v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ m v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ m.support, (m v * w v + if w v = 0 then (q v).natDegree else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with core_arithmetic_eq_lem_15176
        · refine le_add_left ((mvpoly_poly_nat_deg_le_lem_20 v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hs v core_arithmetic_eq_lem_15176).2.map _)).trans
            Polynomial.natDegree_map_le
        · rw [add_zero, X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)
    _ ≤ Finsupp.weight w m + ∑ v ∈ s, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_filter]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset fun v core_arithmetic_eq_lem_15176 =>
          (hs v (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2).1)

private theorem witt_subspace_prop_of_poly_lem {A : Type*} [CommRing A] [Algebra k A] (z : σ → A)
    (hz : ∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) (m : σ →₀ ℕ) :
    aeval z (IsMvpolyPolyEqZeroPred48 (k := k) w q m) = m.prod fun v e => z v ^ e := by
  rw [IsMvpolyPolyEqZeroPred48, Finsupp.prod, map_prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · have h := congrArg (Polynomial.aeval (z v))
      (Polynomial.modByMonic_add_div (Polynomial.X ^ m v) ((q v).map (Int.castRingHom k)))
    rw [map_add, map_mul, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, hz v core_arithmetic_eq_lem_15176,
      zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
    rw [← algebraMap_eq, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply, aeval_X,
      ← algebraMap_int_eq, h]
  · simp

end Reduction

private theorem sum_le_of_mvpoly_poly_lem_26 {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (T : ι → MvPolynomial σ R) (n : ι → ℕ) {N : ℕ}
    (hT : ∀ i ∈ s, (T i).IsWeightedHomogeneous w (n i)) (hn : ∀ i ∈ s, n i ≤ N) :
    (∑ i ∈ s, T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [hT i hi (mem_support_iff.mp hd)]
  exact hn i hi

theorem supp_mem_lem_4 : MvpolyPolyWeightedHomogStruct4 := by
  classical
  intro σ k _ w w' q s hs d G hG
  have hw : ∀ m ∈ G.support, Finsupp.weight w m = d := fun m hm => hG (mem_support_iff.mp hm)
  refine ⟨∑ m ∈ G.support, C (G.coeff m) * IsMvpolyPolyEqZeroPred48 w q m, ?_, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    exact hw m hm ▸ (witt_subspace_prop_lem_358 w q (fun _ h => h) m).C_mul _
  · refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw m hm]
    exact witt_subspace_prop_lem_474 w q (fun v core_arithmetic_eq_lem_15176 => ⟨(hs v core_arithmetic_eq_lem_15176).1, (hs v core_arithmetic_eq_lem_15176).2.1⟩) m
  · refine sum_le_of_mvpoly_poly_lem_26 _ _ (Finsupp.weight w') (fun m _ => ?_)
      (fun m hm => le_weightedTotalDegree w' hm)
    exact (witt_subspace_prop_lem_358 w q (fun v core_arithmetic_eq_lem_15176 => (hs v core_arithmetic_eq_lem_15176).2.2) m).C_mul _
  · intro A _ _ z hz
    conv_rhs => rw [G.as_sum]
    simp only [map_sum, map_mul, aeval_C, aeval_monomial, witt_subspace_prop_of_poly_lem w q z hz]

end Arithmetic2.AbelianHeights.ExplicitInequalities
