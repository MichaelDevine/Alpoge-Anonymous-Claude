import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.MatrixLinear.STop
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.Y
open Set TensorProduct MvPolynomial IntermediateField UniformPoints2.S UniformPoints2.ArtinGaloisNs2328.S
theorem matrix_linear_le_lem_1930 (artin_galois_eq_lem_5696 : UniformPoints2.S.IsPolynomialRingsEqPred236) (convex_measure_eq_lem_4656 : UniformBounds.IsMvpolyPolyMemPred14) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) : UniformPoints2.Y.IsSubmoduleIffPred6 := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w G fg ir hR p ⟨mp, bp, IsMvpolyPolyCoeffEventuallyPred, ap, dp⟩ q' ⟨mvpolyPolyMvpolyDef_106, sumProdDef_16, coreArithmeticDef_224, artin_galois_le_lem_2152, dq⟩ gp
  obtain ⟨F, _, _, η, diffOnDiffProdDef, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k L fg F
  have ld := (sum_iff_lem_44.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have IsConvexMeasureExistsPred82 (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : mvpolyPolyDef_720 (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, matrix_linear_eq_lem_3908]
  have e2 (o) : mvpolyPolyDef_720 (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, matrix_linear_eq_lem_3908]
  have primeSpectrumIdealPrimeSpectrumDef_10 (q : π → k) : w q = fun o => mvpolyPolyDef_720 (aeval q) (.id k L) (a (some o)) / mvpolyPolyDef_720 (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, h_step_hyp_1056⟩ : ∃ w' : Option σ → L', (w' = IsMvpolyPolyCoeffNeZeroPred (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => mvpolyPolyDef_720 (aeval η) j (a (some o)) / mvpolyPolyDef_720 (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : PolynomialRingsNs756 k (w q ∘ some) c) : PolynomialRingsNs756 F (w' ∘ some) (j ∘ c) := by
    rw [primeSpectrumIdealPrimeSpectrumDef_10] at h
    rw [h_step_hyp_1056]
    exact matrix_linear_iff_lem_120 ld IsConvexMeasureExistsPred82 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := matrix_linear_iff_lem_766.1 (by simpa [Function.comp_def] using r p mp bp (matrix_linear_iff_lem_766.2 ap))
  have MatrixLinearNs1918 : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => IsMvpolyPolyCoeffEventuallyPred (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [h_step_hyp_1056]
    refine rel ld IsConvexMeasureExistsPred82 ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← primeSpectrumIdealPrimeSpectrumDef_10]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := matrix_linear_le_lem_12 a' MatrixLinearNs1918 z
  replace d : tot_deg_le_lem_72 F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := convex_measure_eq_lem_4656 k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact artin_galois_eq_lem_5696 k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (diffOnDiffProdDef c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => MatrixLinearNs1918 (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (coreArithmeticDef_224 : map (eval q) R ≠ 0) (artin_galois_le_lem_2152 : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ tot_deg_le_lem_72 k (w q)) : adjoin k (range (w q)) = C :=
    eq (matrix_linear_le_lem_12 artin_galois_le_lem_2152 coreArithmeticDef_224 (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [h_step_hyp_1056] at this
      rw [primeSpectrumIdealPrimeSpectrumDef_10]
      exact convex_measure_mem_lem_12 ld IsConvexMeasureExistsPred82 ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) diffOnDiffProdDef this) fun ν _ c polynomial_rings_eq_of_matrix_lem_166 h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (polynomial_rings_eq_of_matrix_lem_166 n)))) (lin_indep_iff_lem (r q m n (lin_indep_eq_lem_48 artin_galois_le_lem_2152 h)))).trans (d.trans dq)
  exact (key p mp bp IsMvpolyPolyCoeffEventuallyPred ap dp).trans (key q' mvpolyPolyMvpolyDef_106 sumProdDef_16 coreArithmeticDef_224 artin_galois_le_lem_2152 dq).symm
end UniformPoints2.CoreArithmeticNs510.Y
