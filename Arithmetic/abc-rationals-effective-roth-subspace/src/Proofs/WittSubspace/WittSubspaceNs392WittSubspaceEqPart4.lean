import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace Arithmetic2.WittSubspaceNs392

theorem witt_subspace_eq_lem_736 {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem witt_subspace_eq_lem_2200 (p : ℕ) {m : ℕ} (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    absDef_436 p b 0 + absDef_436 p b 1 = WittSubspaceNs404.wt p b := by
  simp only [absDef_436, WittSubspaceNs404.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem supp_le_of_coeff_lem {u ω : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ}
    {z : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))}
    (hz : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω v))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact WittJetPolynomials.polynomial_rings_mem_lem_514 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem coeff_mem_lem_168 {ι : Type} {dep : ι → ℕ} (l : ι) {u : ConvexMeasureNs106 dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p dep K l).coeff).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (c j) := by
  simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with prop_fld_236 hj
  · subst prop_fld_236
    exact WittJetPolynomials.mono_mem_lem_14 u hc (WittJetPolynomials.mvpolyPolyDef_300 K u).one
  · exact WittJetPolynomials.mono_mem_lem_14 u (hle j hj (Nat.pos_of_ne_zero prop_fld_236)) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

end Arithmetic2.WittSubspaceNs392
