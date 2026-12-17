module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem of_ring_hom_lem_161 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : aux_sym_6190 e fun i => f (v i)) : aux_sym_6190 e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 f.toIntAlgHom v H).symm

theorem aux_lem_9777 (S : AuxNs1802) {g : ℕ} {θ : S.k} (hA : S.AuxNs87 g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.AuxStruct13 K₀) (h_step_41578 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AuxNs3565 g Z h_step_41578 ζ T₀ ∧ S.aux_sym_2671 Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, h_step_41578, ζ, T₀, aux_sym_5944, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let h_step_10285 : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have h_step_48948 : S.ω.auxDef_5983 h_step_41578 h_step_10285 := by
    refine ⟨aux_sym_5944.1.1, Subtype.ext aux_sym_5944.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (K₀.val.restrictScalars S.k) h_step_10285 (S.ρ i)
    exact this.symm.trans (aux_sym_5944.1.2.2 i)
  obtain ⟨Z₀, h_step_50784⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_48948.2.2
    ⟨h_step_41578, h_step_48948.1, by rw [h_step_48948.2.1]; exact one_ne_zero⟩
  have aux_sym_5060 : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ h_step_50784) aux_sym_5944.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, h_step_41578, h_step_10285, T₀,
    ⟨h_step_48948, h_step_50784, AlgebraicIndependent.of_comp K₀.val aux_sym_5944.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine of_ring_hom_lem_161 K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := aux_sym_5944.2.2.2 l
    unfold aux_sym_9536 at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.eq_of_alg_hom_lem_17 K₀.val Z₀, aux_sym_5060, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem alg_hom_exists_of_intermediate_field_lem (S : AuxNs1802) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} {h_step_41578 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.auxDef_5983 h_step_41578 ζ) (aux_sym_5944 : Z.AuxNs346 ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (h_step_18853 : S.aux_sym_2671 Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.AuxStruct13 S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.aux_sym_9847 Z := (S.aux_iff_lem_1318 Z c).2 fun p _ => by rw [h_step_18853]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S ⟨h_step_41578, ζ, hζ, aux_sym_5944, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold AuxNs1802.const
    rw [S.G.aux_eq_lem_195, e]
  rw [S.G.aux_eq_lem_195, hcomp, ← S.G.aux_eq_lem_195, ht, map_add, hconst]

end AuxNs3019.AuxNs3294.AuxNs3869
