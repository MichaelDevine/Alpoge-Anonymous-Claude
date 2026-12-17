module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.NumberField.NumberFieldMvpolyCard8
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler16
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpoly2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial

namespace AuxNs2655
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

theorem aux_mem_lem_2731 [CharZero k] (h_step_23741 : AuxNs6160) (hρ : AuxNs70 ρ)
    (hσ : AuxNs70 σ) (G : ω.AuxNs4382) (hω : ω.aux_decl_392) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.AuxStruct13 E} (hP : P.AuxNs346 z) (hs : (aux_decl_105 ω σ).AuxNs5216 z) :
    ∃ H : AddSubgroup (G.AuxStruct13 E), Infinite H ∧ ∀ b ∈ H, (P + b).aux_sym_7508 σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, h_step_49849, h_step_52872, hadj, h_step_19038, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.auxDef_5983 o ξ :=
    ⟨hΛ, h_step_52872, fun i => by simpa [aeval_map_algebraMap] using h_step_19038 (Sum.inl i)⟩
  obtain ⟨Ξ, h_step_53136⟩ : ∃ Ξ : G.AuxStruct13 K, Ξ.AuxNs346 ξ :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [h_step_52872]; exact one_ne_zero⟩
  have hsub := h_step_23741 k r ι ρ hρ ω G hω E K o ξ Ξ hξ h_step_53136 hadj (derivation_of_intermediate_field_kaehler_lem hω hξ hadj hpos hrank)
  have hP1 : P.AuxNs346 fun l => z l / z o := by
    convert hP.smul (inv_ne_zero h_step_49849) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_step_12322 : Ξ.AuxNs3351 E P :=
    (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_53136 hP1 h_step_52872 (div_self h_step_49849)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.AuxStruct13 E) :=
    { carrier := {b | Ξ.AuxNs3351 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_step_12322
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_step_12322 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_step_12322 ha h_step_12322
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := mvpoly_ring_hom_lem_14 (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_step_38171
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.AuxStruct13 E, p.AuxNs346 x ∧ Ξ.AuxNs3351 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_step_52872])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.AuxStruct13 E, p.AuxNs346 x :=
        AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (h_step_19038 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_53136 hp h_step_52872 hxo).2 (hmem x hx), hxo⟩
    choose! pt aux_sym_2202 using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := aux_sym_2202 x hx
      obtain ⟨hpy, -, hyo⟩ := aux_sym_2202 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.aux_lem_11091 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_step_34674 : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (aux_sym_2202 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, h_step_34674 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have h_step_30134 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (h_step_53136.aux_sym_7477 hσ).2 fun i => by simpa [aeval_map_algebraMap] using h_step_19038 (Sum.inr i)
    have hb' : Ξ.AuxNs3351 E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_step_30134 i)
    rwa [aeval_map_algebraMap] at this

theorem aux_lem_5924 (hρ : AuxNs70 ρ) (hσ : AuxNs70 σ) (G : ω.AuxNs4382) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.AuxStruct13 L} (h : Q.aux_sym_7508 σ) : (G.map hρ f Q).aux_sym_7508 σ := by
  have hQ := AuxNs3590.AuxStruct13.aux_lem_21389 Q
  refine ((G.aux_lem_17408 hρ f hQ).aux_sym_7477 hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.aux_sym_7477 hσ).1 h i, map_zero]

end AuxNs2655

open AuxNs2655 in
theorem aux_lem_25350 : AuxNs2655 := by
  intro h_step_23741 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω aux_sym_446 hsize σ hσ hcard h_step_34880 F E _ _ _ _ _ _ _ _ z P hP h_step_20619
  have h_step_18620 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.aeval_lem_2 hρ i
    · exact (hP.aux_sym_7477 hσ).1 h_step_20619 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := h_step_18620 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.aux_lem_175
  have h_step_49849 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : InteriorInternal ω.Λ z := ⟨o, hΛ, h_step_49849⟩
  by_cases hs : (aux_decl_105 ω σ).AuxNs5216 fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.AuxStruct13 (AlgebraicClosure F), P'.AuxNs346 z' :=
      AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_step_49849⟩
    obtain ⟨H', h_step_33698, h_step_17832⟩ := aux_mem_lem_2731 h_step_23741 hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine AuxNs3590.AuxStruct13.AuxNs346.ext (G.aux_lem_17408 hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := h_step_33698
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.aux_lem_266 hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.aux_lem_266 hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact aux_lem_5924 hρ hσ G f (h_step_17832 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (of_mvpoly_lem_120 hρ hσ) (aux_decl_105 ω σ)
      (of_mvpoly_lem_158 σ hω) (aux_lem_31560 σ aux_sym_446) (of_number_field_mvpoly_lem_24 hsize hcard h_step_34880) F z hz hint hs

end AuxNs3019.AuxNs3294
