module
public import Proofs.MvPolynomial.MvpolyPolyPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_5167.aux_sym_6953 MvPolynomial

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

private theorem eval_mem_of_mvpoly_poly_lem (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.aux_sym_6678 _ hq 0
  rw [aeval_eq_zero_of_mvpoly_lem_42, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem aux_lem_14734 : mvpolyPolyAevalDef_12 := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (eval_mem_of_mvpoly_poly_lem 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end aux_sym_5167.aux_sym_6953.AuxNs3439
