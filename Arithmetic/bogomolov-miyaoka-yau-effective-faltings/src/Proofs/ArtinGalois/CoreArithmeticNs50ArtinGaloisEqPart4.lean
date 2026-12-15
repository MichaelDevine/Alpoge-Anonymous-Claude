import Proofs.ArtinGalois.ArtinGaloisNs1330PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1330 ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace ArtinGaloisNs1570

theorem artin_galois_eq_lem_14 {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (core_arithmetic_eq_lem_2118 : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := artin_galois_exists_lem_874 tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toMatrixLinearNs42 x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [inj_eq_lem_506, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 core_arithmetic_eq_lem_2118)
  have hj : ∀ p, j (toMatrixLinearNs42 x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toMatrixLinearNs42 x)) = 0 := by rw [artin_galois_eq_lem_4588, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toMatrixLinearNs42 x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← polynomial_rings_eq_lem_2556 top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', artin_galois_eq_lem_5316, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (polynomial_rings_eq_lem_2556 top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← inj_eq_lem_506, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end ArtinGaloisNs1570
open ArtinGaloisNs1570

theorem artin_galois_eq_lem_4186 (h : CoreArithmeticStruct186) : ArtinGaloisNs86 := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' artin_galois_eq_of_matrix_lem tr m top hG core_arithmetic_eq_lem_2118 top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ artin_galois_eq_of_matrix_lem
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := artin_galois_eq_of_matrix_lem a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have polynomial_rings_mem_lem_236 : y ∈ V.V := linear_recurrence_mem_of_coeff_val_lem V.V m'.ne_zero (fun i => by
    simpa using (artin_galois_eq_of_zmod_lem_24 V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((artin_galois_eq_lem_5316 x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, mvpolyPolyMvpolyDef_202⟩ : ∃ φ : M →+* V.PolynomialRingsStruct14, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.zmodZmodDef x ∧
      φ y' = V.zmodZmodDef y := by
    let _ := ((algebraMap (ResidueField W) V.PolynomialRingsStruct14).comp e.symm.toRingHom).toAlgebra
    refine artin_galois_eq_lem_14 core_arithmetic_eq_lem_2118 (artin_galois_iff_lem_116.2 fun ⟨a, ha⟩ => artin_galois_iff_lem_116.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (artin_galois_eq_of_zmod_lem_24 V hV.1 polynomial_rings_mem_lem_236 G).2
    rw [hG, V.core_arithmetic_eq_zero_lem_196, artin_galois_eq_lem_2608] at this
    rw [artin_galois_eq_lem_2608, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.PolynomialRingsStruct14) (e.symm_apply_eq.2 (he a).symm)
  let μ : ArtinGaloisNs82 k M (ResidueField W) V.PolynomialRingsStruct14 := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.zmodZmodDef x⟯ V.PolynomialRingsStruct14 = G.natDegree * μ.deg_ne_lem := by
    have := finrank_eq_lem_246 μ k⟮x'⟯.toSubfield
    rw [← finrank_eq_lem_4] at this
    rw [hd, ← ex]
    exact this
  have le := finrank_le_lem top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := separable_exists_lem_6 core_arithmetic_eq_lem_2118
    rw [hd]; exact finrank_pos
  have d1 : μ.deg_ne_lem = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.matrix_linear_lt_lem_2
  rw [d1, mul_one] at sum
  have one : tot_deg_sum_prod_exists_lem W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := separable_exists_lem_6 ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.zmodZmodDef x⟯ V'.PolynomialRingsStruct14 = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.finrank_surj_iff_lem.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, polynomial_rings_mem_lem_236, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 mvpolyPolyMvpolyDef_202.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.val_fld_1770 K L W hW x tr c ∅ (by simp)
  rw [(ArtinGaloisNs82.prime_spectrum_ideal_norm_ideal_le_lem_2 d1).2.2.1]
  simpa [one, hD, hE, Comp2.g] using this

end Arithmetic2.CoreArithmeticNs50
