module
public import Proofs.WittSubspace.AbelianHeightsCoreArithmeticNs3336

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private theorem supp_iff_lem_8 {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h core_arithmetic_eq_lem_15176 => (h core_arithmetic_eq_lem_15176).resolve_left core_arithmetic_eq_lem_15176, fun h core_arithmetic_eq_lem_15176 => .inr (h core_arithmetic_eq_lem_15176)⟩

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_200 {σ R : Type*} [CommSemiring R]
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
      refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
      simp only [(supp_iff_lem_8 w s).mp hs v core_arithmetic_eq_lem_15176, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, core_arithmetic_eq_lem_15176, hwv⟩ := not_forall₂.mp (mt (supp_iff_lem_8 w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem poly_mem_lem_12 (𝒞 : Cone) (v : 𝒞.θ ⊕ 𝒞.η)
    (core_arithmetic_eq_lem_15176 : 𝒞.mvpolyPolyIdealDef v = 0) : ∃ q : Polynomial ℤ, q.Monic ∧ q.eval₂ C (X v) ∈ 𝒞.I := by
  obtain t | y := v
  · simp [Cone.mvpolyPolyIdealDef] at core_arithmetic_eq_lem_15176
  obtain ⟨q, hq, hI⟩ := 𝒞.integral y
  refine ⟨q.map constantCoeff, hq.map _, ?_⟩
  have h := 𝒞.IsMatrixLinearIffPred80 _ hI 0
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_200, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [show 𝒞.wt y = 0 by simpa [Cone.mvpolyPolyIdealDef] using core_arithmetic_eq_lem_15176]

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

private def IsMvpolyPolyEqZeroPred48 (s : σ →₀ ℕ) : MvPolynomial σ k :=
  s.prod fun v e => if w v = 0 then
    ((Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else X v ^ e

private theorem witt_subspace_prop_lem_358 (s : σ →₀ ℕ) :
    (IsMvpolyPolyEqZeroPred48 (k := k) w q s).IsWeightedHomogeneous w (Finsupp.weight w s) := by
  rw [Finsupp.weight_apply, IsMvpolyPolyEqZeroPred48, Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · simpa [core_arithmetic_eq_lem_15176] using mvpoly_poly_weighted_homog_prop_lem_6 w core_arithmetic_eq_lem_15176 _
  · exact (isWeightedHomogeneous_X k w v).pow _

private theorem witt_subspace_prop_lem_474 [Fintype σ] (hq : ∀ v, (q v).Monic)
    (s : σ →₀ ℕ) :
    (IsMvpolyPolyEqZeroPred48 (k := k) w q s).totalDegree ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ s.support, (if w v = 0 then
          ((Polynomial.X ^ s v %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v)) else
          X v ^ s v : MvPolynomial σ k).totalDegree
      ≤ ∑ v ∈ s.support, (s v * w v + (q v).natDegree) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with core_arithmetic_eq_lem_15176
        · refine le_add_left ((mvpoly_poly_nat_deg_le_lem_20 v _).trans ?_)
          exact (Polynomial.natDegree_modByMonic_le _ ((hq v).map _)).trans
            (Polynomial.natDegree_map_le)
        · refine le_add_right ?_
          rw [X_pow_eq_monomial]
          refine (totalDegree_monomial_le _ _).trans ?_
          simpa using Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)
    _ ≤ Finsupp.weight w s + ∑ v, (q v).natDegree := by
        rw [Finset.sum_add_distrib, Finsupp.weight_apply, Finsupp.sum]
        exact add_le_add (by simp) (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private theorem poly_mem_of_mvpoly_lem_4 {I : Ideal (MvPolynomial σ ℤ)} {v : σ}
    (hI : (q v).eval₂ C (X v) ∈ I) (e : ℕ) :
    X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) ∈
      I.map (map (Int.castRingHom k)) := by
  have h := congrArg (Polynomial.eval₂ C (X v : MvPolynomial σ k))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ e) ((q v).map (Int.castRingHom k)))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  have mvpoly_poly_coeff_eq_lem_106 : ((q v).map (Int.castRingHom k)).eval₂ C (X v) =
      map (Int.castRingHom k) ((q v).eval₂ C (X v)) := by
    rw [Polynomial.hom_eval₂, map_X, map_comp_C, Polynomial.eval₂_map]
  rw [show X v ^ e - (Polynomial.X ^ e %ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) =
      ((q v).map (Int.castRingHom k)).eval₂ C (X v) *
        (Polynomial.X ^ e /ₘ (q v).map (Int.castRingHom k)).eval₂ C (X v) by
    rw [← h]; ring, mvpoly_poly_coeff_eq_lem_106]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hI)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_72 {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ∀ v, w v = 0 → (q v).eval₂ C (X v) ∈ I) (s : σ →₀ ℕ) :
    monomial s 1 - IsMvpolyPolyEqZeroPred48 (k := k) w q s ∈ I.map (map (Int.castRingHom k)) := by
  rw [← Ideal.Quotient.eq, monomial_eq, C_1, one_mul, IsMvpolyPolyEqZeroPred48, Finsupp.prod,
    Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with core_arithmetic_eq_lem_15176
  · exact Ideal.Quotient.eq.mpr (poly_mem_of_mvpoly_lem_4 q (hI v core_arithmetic_eq_lem_15176) _)
  · rfl

end Reduction

theorem poly_exists_lem_6 : IsMvpolyPolyWeightedHomogExistsPred30 := by
  classical
  intro 𝒞
  have key : ∀ v, ∃ q : Polynomial ℤ, q.Monic ∧ (𝒞.mvpolyPolyIdealDef v = 0 → q.eval₂ C (X v) ∈ 𝒞.I) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : 𝒞.mvpolyPolyIdealDef v = 0
    · obtain ⟨q, hq, hI⟩ := poly_mem_lem_12 𝒞 v core_arithmetic_eq_lem_15176
      exact ⟨q, hq, fun _ => hI⟩
    · exact ⟨1, Polynomial.monic_one, fun h => absurd h core_arithmetic_eq_lem_15176⟩
  choose q hq hI using key
  refine ⟨∑ v, (q v).natDegree, fun k _ d G hG => ?_⟩
  have hw : ∀ s ∈ G.support, Finsupp.weight 𝒞.mvpolyPolyIdealDef s = d := fun s hs =>
    hG (mem_support_iff.mp hs)
  refine ⟨∑ s ∈ G.support, C (G.coeff s) * IsMvpolyPolyEqZeroPred48 𝒞.mvpolyPolyIdealDef q s, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    exact hw s hs ▸ (witt_subspace_prop_lem_358 _ q s).C_mul _
  · refine totalDegree_finsetSum_le fun s hs => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, ← hw s hs]
    exact witt_subspace_prop_lem_474 _ q hq s
  · have h : G - ∑ s ∈ G.support, C (G.coeff s) * IsMvpolyPolyEqZeroPred48 𝒞.mvpolyPolyIdealDef q s =
        ∑ s ∈ G.support, C (G.coeff s) * (monomial s 1 - IsMvpolyPolyEqZeroPred48 𝒞.mvpolyPolyIdealDef q s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, C_mul_monomial, mul_one,
        support_sum_monomial_coeff]
    rw [h]
    exact Ideal.sum_mem _ fun s _ =>
      Ideal.mul_mem_left _ _ (witt_subspace_prop_of_mvpoly_poly_lem_72 _ q hI s)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
