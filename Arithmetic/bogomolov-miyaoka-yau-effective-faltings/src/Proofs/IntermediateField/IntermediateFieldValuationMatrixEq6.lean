import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_2486

theorem eq_of_intermediate_field_alg_hom_lem_5 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : IntermediateField K Ω}
    (γ : Ω ≃ₐ[B] Ω) {a : Ω} (ha : a ∈ B) : γ a = a :=
  γ.commutes ⟨a, ha⟩

def aux_decl_284 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) : (Ω ≃ₐ[B] Ω) →* (Ω ≃ₐ[A] Ω) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => eq_of_intermediate_field_alg_hom_lem_5 γ (h a.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem eq_of_intermediate_field_lem_34 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) (γ : Ω ≃ₐ[B] Ω) (a : Ω) : aux_decl_284 h γ a = γ a := rfl

theorem aux_sym_99 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (z : F)
    (hz : ∀ c : Ω, z ≠ algebraMap Ω F c) : Transcendental Ω z := by
  intro ha
  have hi := ha.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact hz c hc.symm

theorem intermediate_field_i_sup_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {ι : Type} [Finite ι]
    (N : ι → AuxNs345 L t) :
    FiniteDimensional L⟮t⟯ (⨆ i, (N i).1 : IntermediateField L⟮t⟯ Ω) := by
  have : ∀ i, FiniteDimensional L⟮t⟯ (N i).1 := fun i => (N i).2
  exact IntermediateField.finiteDimensional_iSup_of_finite

end aux_sym_2486

theorem aux_sym_2486 : auxDef_6162 := by
  intro k L Ω F _ _ _ _ _ _ t ht C Φ
  have := ht.closed
  choose aux_sym_5807 h_step_21305 using C.cont
  refine ⟨?_, ?_⟩
  ·
    let aux_sym_3759 : IntermediateField L⟮t⟯ Ω := ⨆ u : Φ, (aux_sym_5807 u.1).1
    have h0 : FiniteDimensional L⟮t⟯ aux_sym_3759 := aux_sym_2486.intermediate_field_i_sup_lem fun u : Φ => aux_sym_5807 u.1
    have := C.N.2
    let N' : AuxNs345 L t := ⟨C.N.1 ⊔ aux_sym_3759, IntermediateField.finiteDimensional_sup _ _⟩
    have hle : C.N.1 ≤ N'.1 := le_sup_left
    refine ⟨⟨N', C.X, C.ρ.comp (aux_sym_2486.aux_decl_284 hle), fun γ c => C.aux_sym_1933 _ c, fun γ => C.fix _,
      fun f => ⟨aux_sym_5807 f, fun γ hγ => h_step_21305 f _ hγ⟩⟩, rfl, hle, fun γ u hu => ?_⟩
    show C.ρ (aux_sym_2486.aux_decl_284 hle γ) u = u
    refine h_step_21305 u _ fun a ha => ?_
    rw [aux_sym_2486.eq_of_intermediate_field_lem_34]
    refine aux_sym_2486.eq_of_intermediate_field_alg_hom_lem_5 γ ?_
    exact le_sup_right (a := C.N.1) ((le_iSup (fun u : Φ => (aux_sym_5807 u.1).1) ⟨u, hu⟩) ha)
  · intro b w z hw
    have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := by
      intro c hc
      have := (hw c).2
      rw [hc, sub_self, map_zero] at this
      exact absurd this (ne_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have aux_sym_6778 := aux_sym_2486.aux_sym_99 z hnc
    have hfin : FiniteDimensional Ω⟮z⟯ F := (k.aux_sym_5632.aux_sym_5160 Ω F z hnc).1
    obtain ⟨n, v, hinj, hlist⟩ := k.fld_369 L Ω F b.1 (k.aux_lem_516 ht b) z aux_sym_6778 hfin
    have hs : ∀ i j : Fin (n + 1), ∃ f : F, i ≠ j → v i f ≠ v j f := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · by_contra hc
        push Not at hc
        exact hij (hinj (Valuation.ext fun f => (hc f).2))
    choose sep hsep using hs
    let S : Finset F :=
      insert z (Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) => sep p.1 p.2)
    refine ⟨⟨⨆ f : S, (aux_sym_5807 f.1).1, aux_sym_2486.intermediate_field_i_sup_lem fun f : S => aux_sym_5807 f.1⟩,
      fun γ hγ h_step_27897 => ?_⟩
    have hfix : ∀ f ∈ S, C.ρ γ f = f := fun f hf =>
      h_step_21305 f γ fun a ha => hγ a ((le_iSup (fun f : S => (aux_sym_5807 f.1).1) ⟨f, hf⟩) ha)
    let w' : Valuation F ℝ≥0 := w.comap (C.ρ γ : F →+* F)
    have hg : AuxNs4021 b.1 w' z := by
      intro c
      have hz : C.ρ γ z = z := hfix z (Finset.mem_insert_self _ _)
      have hb : b.1 (γ c) = b.1 c := (h_step_27897 c).symm
      refine ⟨?_, ?_⟩
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [C.aux_sym_1933, (hw _).1, hb]
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [map_sub, C.aux_sym_1933, hz, (hw _).2, hb]
    obtain ⟨i, hi⟩ := (hlist w').1 hg
    obtain ⟨j, hj⟩ := (hlist w).1 hw
    have hij : i = j := by
      by_contra aux_sym_8036
      apply hsep i j aux_sym_8036
      rw [hi, hj]
      simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
      rw [hfix]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    intro f
    have := congrArg (fun v : Valuation F ℝ≥0 => v f) (hi.symm.trans (hij ▸ hj))
    simpa [w', Valuation.comap_apply, RingEquiv.coe_toRingHom] using this

end aux_sym_5167.AuxNs6225.AuxNs36
