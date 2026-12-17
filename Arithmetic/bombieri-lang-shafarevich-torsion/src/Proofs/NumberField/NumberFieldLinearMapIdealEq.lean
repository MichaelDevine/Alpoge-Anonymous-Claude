module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
open aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104

private theorem eq_of_ring_hom_alg_hom_lem_49 {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra aux_sym_7787 F]
    [Algebra aux_sym_7787 Ω] {a : K →+* aux_sym_7787} {ψ : L →+* F} (h : AuxNs3603 a ψ) {b c : F →ₐ[aux_sym_7787] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] auxDef_6025 AuxNs6036.schemeRingHomDef_20 in
theorem aux_sym_352 (k : AuxStruct341) {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {F : Type} [Field F] [Algebra aux_sym_7787 F]
    {ψ : A.auxDef_212 →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : AuxNs3603 (algebraMap K aux_sym_7787) ψ)
    (r : AuxNs19 φ x) (h : ringHomAlgHomDef_2 A (algebraMap K aux_sym_7787) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra aux_sym_7787 Φ) (i₁ i₂ μ : F →ₐ[aux_sym_7787] Φ)
      (P Q : A.aux_decl_252 ((algebraMap aux_sym_7787 Φ).comp (algebraMap K aux_sym_7787))), ringHomAlgHomDef_68 i₁ i₂ ∧
      auxDef_6025 P ((i₁ : F →+* Φ).comp ψ) ∧ auxDef_6025 Q ((i₂ : F →+* Φ).comp ψ) ∧
      auxDef_6025 (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (auxDef_13617 μ i₂ φ x = auxDef_13617 i₁ i₂ φ x ∨ auxDef_13617 μ i₂ φ x = -auxDef_13617 i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, h_step_34343⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (b : F →ₐ[aux_sym_7787] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap aux_sym_7787 Ω).comp (algebraMap K aux_sym_7787) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap aux_sym_7787 Ω).comp (algebraMap K aux_sym_7787)) =
        (algebraMap aux_sym_7787 Ω').comp (algebraMap K aux_sym_7787) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt aux_sym_2202 uniq using fun (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (b : F →ₐ[aux_sym_7787] Ω) =>
    (k.aux_sym_2087 K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω')
      (b : F →ₐ[aux_sym_7787] Ω), A.schemeRingHomDef_20 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.aux_sym_2087 K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (aux_sym_2202 _ b))
  let G : AuxNs395 F := ⟨fun Ω _ _ => .of (A.aux_decl_252 ((algebraMap aux_sym_7787 Ω).comp (algebraMap K aux_sym_7787))),
    fun l => A.schemeRingHomDef_20 _ (base l), fun b => pt _ b,
    fun b c e => eq_of_ring_hom_alg_hom_lem_49 hψ (((k.aux_sym_2087 K _ A _).2.1 _ _ (aux_sym_2202 _ c)).2 _ (by have := aux_sym_2202 _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c h_step_4094 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.aux_sym_8998 F F).2 Ω b c).2.2 Φ i₁ i₂ p h_step_4094
      refine ⟨l.comp μ, ?_, fun n y hy => ?_⟩
      · change pt Ω _ = pt Ω _ + pt Ω _
        rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
      · let _ := (i₂ : F →+* Φ).toAlgebra
        let _ := (l.comp i₂ : F →+* Ω).toAlgebra
        exact (d n y hy).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
          (LinearMap.ker_eq_bot.2 l.injective),
    ι, by
      change pt F _ = -pt F _
      rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]⟩
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨s, -⟩ := (k.aux_sym_9273 K (algebraMap K aux_sym_7787)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.aux_sym_1397 F G s g φ x Φ i₁ i₂ φ' x' r p h_step_34343).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1241
