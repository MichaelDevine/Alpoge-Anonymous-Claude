import Proofs.PolynomialRings.PolynomialRingsNs1282MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs1282ConvexMeasureMem
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial CoreArithmeticNs3662 PolynomialRingsNs1282

theorem polynomial_rings_eq_lem_5334 : IsMatrixLinearEqPred1676 := by
  intro _ hL hT
  refine ⟨fun p D h => coeff_eq_of_mvpoly_poly_lem_54 p D h, fun D y => deg_tot_deg_le_lem_6 D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C p
    refine ⟨fun h a ha => ha p h, fun h => ?_⟩
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    have hp : p ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [mem_zeroLocus_iff] at ha
      change eval a p = 0
      exact h a fun q hq => ha q (RingHom.mem_ker.2 hq)
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
    exact RingHom.mem_ker.1 hp
  · intro C G h_ne_zero_hyp_1506 h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G h_ne_zero_hyp_1506
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, h_eq_hyp_5670⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 h_eq_hyp_5670⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := polynomial_rings_dvd_of_mvpoly_poly_lem_2 C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨monoDef_18 G hG, polynomial_rings_eq_zero_of_mvpoly_poly_lem_166 G hG⟩
  · intro Γ D y a hD hy ha
    exact polynomial_rings_eq_lem_1138 hT hD hy ha
  · intro Γ D y hD hy
    exact irred_tot_deg_le_lem hL hT hD hy

end Arithmetic2.EffectiveForm
