import Proofs.IntermediateField.IntermediateFieldMvpolyPoly90
import Proofs.MvPolynomial.MvpolyComplexFinset6
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial AuxNs6291 AuxNs3750

theorem aux_sym_7959 : auxDef_11948 := by
  intro _ hL hT
  refine ⟨fun p D h => aux_sym_1402 p D h, fun D y => aux_sym_10888 D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro C G h_step_41509 h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G h_step_41509
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, h_step_32617⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 h_step_32617⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := of_mvpoly_complex_lem_2 C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨auxDef_11575 G hG, aeval_eq_zero_of_mvpoly_complex_lem_7 G hG⟩
  · intro Γ D y a hD hy ha
    exact eval_lem_11 hT hD hy ha
  · intro Γ D y hD hy
    exact mvpoly_le_lem_171 hL hT hD hy

end aux_sym_5167.aux_sym_7037
