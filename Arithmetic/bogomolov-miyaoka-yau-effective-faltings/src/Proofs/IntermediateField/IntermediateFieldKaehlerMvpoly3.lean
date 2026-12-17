import Proofs.Scheme.SchemeIntermediateFieldNumberField34
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

open SchemeIntermediateFieldNs6 in
theorem aux_lem_31230 (h : AuxStruct102) : aux_sym_5586.AuxNs273 := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.aux_lem_7012 y
  obtain ⟨u, hu⟩ := ((aux_sym_6007.fld_735 _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := aux_sym_6007.fld_1927 _ _ χ.δ χ.fld_2489 u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, aux_sym_1252⟩ := aux_lem_27478 aux_sym_6007 _ χ.toAuxStruct203 _ _ _ _ S.base mU
  have un : AuxNs5534 (aux_sym_234 S.q) (χ.ι (χ.δ u)) := ((aux_sym_6007.fld_1671 _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (aux_iff_lem_6 (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, aux_sym_1252.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.fld_2305 K L Φ d S
    obtain ⟨aux_sym_6713, -, g2, -⟩ := hγ _ specializes_rfl
    have aux_sym_1959 := ((AuxNs2287 aux_sym_6007 Φ.toAuxStruct323).2.2 _).2.2 S.off
    have aux_sym_2519 := aux_lem_9223 (aux_lem_9223 un (χ.unit _ mU)) aux_sym_1959
    obtain ⟨e', he⟩ := ex aux_sym_2519.2.1
    have c0 := (aux_sym_6007.fld_2580 Φ.toAuxStruct314 (aux_sym_234 S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := aux_sym_1959.1
      simp only [AuxStruct323.aux_decl_95]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((aux_iff_lem_6 he).2 aux_sym_2519) aux_sym_6713) this.symm
  · obtain ⟨n, P, -⟩ := χ.fld_2489
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (aux_sym_1252.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end aux_sym_5167.AuxNs99.aux_sym_5586
