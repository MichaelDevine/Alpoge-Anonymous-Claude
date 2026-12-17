import Proofs.MvPolynomial.MvpolyMatrixDet56

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace aux_sym_7646.E

theorem aux_lem_31845 : AuxStruct3 → AuxStruct338 → submoduleDef_39 → detDef_21 → auxDef_9258 := by
  rintro aux_sym_6199 - aux_sym_6886 ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 aux_sym_3431 => ⟨(st σ).1, fun O aux_sym_10744 ⟨pr, aux_sym_5355⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq aux_sym_10744
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (aux_sym_407 d (map O.subtype F₀)).comap (map O.subtype) = aux_decl_279 (gen (aux_sym_6351 d F₀)) := Ideal.ext fun f => by
    rw [aux_sym_5355.cut, show {g | g ∈ (aux_sym_407 d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (aux_sym_6351 d F₀)) : Set (aux_sym_123 N O)) from Set.ext fun g => (aux_sym_6886 s N n d a b L O F₀ aux_sym_3431 pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (aux_sym_6351 d F₀)) : Set (aux_sym_123 N O)) = gen (aux_sym_6351 d F₀) from
        Submodule.span_span_of_tower O (aux_sym_123 N O) _]
    rfl
  rw [e] at aux_sym_5355
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (aux_sym_6199.aux_sym_6299 s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := aux_sym_5355.canonical
    obtain ⟨w, c, aux_sym_3055, aux_sym_2416, -⟩ := (((aux_sym_6199.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((aux_sym_6199.gen N O _ _).1 k φ x).2 o).2 n w ⟨aux_sym_3055, aux_sym_2416⟩).2.1
  · have e2 : aux_decl_279 ((aux_decl_279 (gen (aux_sym_6351 d F₀))).map (map (residue O))) = aux_sym_407 d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (aux_sym_6199.aux_sym_6351 s N d).1
      rw [aux_sym_407, show aux_sym_6351 d (map (residue O) F₀) = aux_sym_10091 (residue O) (aux_sym_6351 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, aux_sym_10091, coeff_map, coeff_map, ht], ((aux_sym_6199.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((aux_sym_6199.sat N _ _).2.2.1 _ ((aux_sym_6199.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (aux_sym_6199.sat N _ _).2.1.le)
        ((aux_sym_6199.sat N _ _).2.2.1 _ (Ideal.map_mono (aux_sym_6199.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans aux_sym_10744)) a0 aux_sym_3431.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans aux_sym_3431.aux_sym_3079)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((aux_sym_6199.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b aux_sym_5355)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end aux_sym_7646.E
