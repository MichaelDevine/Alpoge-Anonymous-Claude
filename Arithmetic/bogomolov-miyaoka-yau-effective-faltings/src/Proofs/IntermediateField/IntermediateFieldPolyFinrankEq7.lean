import Proofs.IntermediateField.IntermediateFieldValuationPoly8
import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99
open AuxNs3036 aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace IntermediateFieldPolyNs13

theorem aux_lem_83 {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (aux_sym_1141 : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := poly_alg_hom_eq_lem_54 tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toAuxStruct17 x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [alg_hom_aeval_eq_of_poly_lem_20, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 aux_sym_1141)
  have hj : ∀ p, j (toAuxStruct17 x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toAuxStruct17 x)) = 0 := by rw [aeval_eq_of_poly_lem_23, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toAuxStruct17 x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← aux_eq_lem_5778 top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', poly_alg_hom_eq_lem_40, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (aux_eq_lem_5778 top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← alg_hom_aeval_eq_of_poly_lem_20, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end IntermediateFieldPolyNs13
open IntermediateFieldPolyNs13

theorem aux_lem_13559 (h : AuxStruct143) : AuxNs428 := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' aux_sym_625 tr m top hG aux_sym_1141 top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ aux_sym_625
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := aux_sym_625 a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have aux_sym_3895 : y ∈ V.V := aux_lem_14276 V.V m'.ne_zero (fun i => by
    simpa using (aux_lem_14690 V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((poly_alg_hom_eq_lem_40 x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, aux_sym_5223⟩ : ∃ φ : M →+* V.auxDef_206, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.aux_sym_27 x ∧
      φ y' = V.aux_sym_27 y := by
    let _ := ((algebraMap (ResidueField W) V.auxDef_206).comp e.symm.toRingHom).toAlgebra
    refine aux_lem_83 aux_sym_1141 (alg_hom_iff_lem_7.2 fun ⟨a, ha⟩ => alg_hom_iff_lem_7.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (aux_lem_14690 V hV.1 aux_sym_3895 G).2
    rw [hG, V.aux_sym_2057, alg_hom_eq_of_poly_ring_hom_lem] at this
    rw [alg_hom_eq_of_poly_ring_hom_lem, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.auxDef_206) (e.symm_apply_eq.2 (he a).symm)
  let μ : aux_sym_328 k M (ResidueField W) V.auxDef_206 := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.aux_sym_27 x⟯ V.auxDef_206 = G.natDegree * μ.aux_sym_377 := by
    have := finrank_eq_of_subfield_lem μ k⟮x'⟯.toSubfield
    rw [← aux_eq_lem_537] at this
    rw [hd, ← ex]
    exact this
  have le := finrank_le_lem top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := aux_lem_9664 aux_sym_1141
    rw [hd]; exact finrank_pos
  have d1 : μ.aux_sym_377 = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.aux_lem_386
  rw [d1, mul_one] at sum
  have one : aux_decl_481 W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := aux_lem_9664 ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.aux_sym_27 x⟯ V'.auxDef_206 = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.aux_iff_lem_962.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, aux_sym_3895, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 aux_sym_5223.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.fld_779 K L W hW x tr c ∅ (by simp)
  rw [(aux_sym_328.aux_sym_369 d1).2.2.1]
  simpa [one, hD, hE, AuxNs5.g] using this

end aux_sym_5167.AuxNs99
