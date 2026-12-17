import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_mem_lem_2495 (hI : auxDef_4706) (hM : auxDef_6758) {D E : AuxNs84 k F} {a b : F}
    (ha : a ∈ aux_sym_2217 k D) (hb : b ∈ aux_sym_2217 k E) : a * b ∈ aux_sym_2217 k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.aux_sym_1014 hM (ha P) (hb P)

private noncomputable def linearMapDef_77 (B : AuxNs84 k F) (s t : F) : (aux_sym_2217 k B × aux_sym_2217 k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((aux_sym_2217 k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((aux_sym_2217 k B).subtype.comp (LinearMap.snd k _ _))

omit [AuxNs699 k F] in
private theorem aux_eq_lem_7752 (B : AuxNs84 k F) (s t : F) (p : aux_sym_2217 k B × aux_sym_2217 k B) :
    linearMapDef_77 B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def linearMapProdDef (hI : auxDef_4706) (hM : auxDef_6758) {A B : AuxNs84 k F} {s t : F}
    (hs : s ∈ aux_sym_2217 k A) (ht : t ∈ aux_sym_2217 k A) : aux_sym_2217 k (B - A) →ₗ[k] aux_sym_2217 k B × aux_sym_2217 k B :=
  LinearMap.prod
    (LinearMap.codRestrict (aux_sym_2217 k B) ((LinearMap.mulLeft k t).comp (aux_sym_2217 k (B - A)).subtype)
      fun w => by
        have h := aux_mem_lem_2495 hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (aux_sym_2217 k B) (-(LinearMap.mulLeft k s).comp (aux_sym_2217 k (B - A)).subtype)
      fun w => by
        have h := aux_mem_lem_2495 hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem linear_map_eq_lem_15 (hP : aux_decl_755) (hL : finrankDef_48) (hN : auxDef_12901) (hI : auxDef_4706)
    (hF : auxDef_3804) (hM : auxDef_6758) {A B : AuxNs84 k F} {s t : F} (hs : s ∈ aux_sym_2217 k A)
    (ht : t ∈ aux_sym_2217 k A) (hs0 : s ≠ 0) (aux_sym_9449 : t ≠ 0)
    (hst : ∀ P : aux_sym_9762 k F, P.aux_sym_61 s + A P = 0 ∨ P.aux_sym_61 t + A P = 0)
    (aux_sym_8921 : 2 * (aux_sym_2928 k F : ℤ) - 2 < (B - A).aux_sym_377) :
    LinearMap.range (linearMapDef_77 B s t) = aux_sym_2217 k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.aux_sym_377 := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := AuxNs84.aux_lem_22815 B A
  have hAB := AuxNs84.aux_lem_25787 A B
  have h_step_10505 := hL k F B (by omega)
  have h_step_2617 := hL k F (B - A) aux_sym_8921
  have h_step_20516 := hL k F (A + B) (by omega)
  have hle : LinearMap.range (linearMapDef_77 B s t) ≤ aux_sym_2217 k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [aux_eq_lem_7752]
    exact add_mem (aux_mem_lem_2495 hI hM hs p.1.2) (aux_mem_lem_2495 hI hM ht p.2.2)
  have aux_sym_5181 : LinearMap.ker (linearMapDef_77 B s t) =
      LinearMap.range (linearMapProdDef (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, aux_eq_lem_7752] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 aux_sym_9449 hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, aux_eq_lem_7752]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (linearMapProdDef (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : aux_sym_2217 k B × aux_sym_2217 k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left aux_sym_9449)
  have hrn := LinearMap.finrank_range_add_finrank_ker (linearMapDef_77 B s t)
  rw [aux_sym_5181, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h_step_42534 : (Module.finrank k (LinearMap.range (linearMapDef_77 B s t)) : ℤ) +
      Module.finrank k (aux_sym_2217 k (B - A)) = Module.finrank k (aux_sym_2217 k B) + Module.finrank k (aux_sym_2217 k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (linearMapDef_77 B s t)) : ℤ) =
      Module.finrank k (aux_sym_2217 k (A + B)) := by omega
  exact_mod_cast h

theorem aux_lem_21251 : auxDef_13774 := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 aux_sym_9449 hst aux_sym_8921 f hf
  rw [← linear_map_eq_lem_15 hP hL hN hI hF hM hs ht hs0 aux_sym_9449 hst aux_sym_8921] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end aux_sym_5167.AuxNs6291
