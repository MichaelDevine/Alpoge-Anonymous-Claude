module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal

private theorem core_arithmetic_eq_lem_25434 {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra ArtinGaloisStruct462 F]
    [Algebra ArtinGaloisStruct462 Ω] {a : K →+* ArtinGaloisStruct462} {ψ : L →+* F} (h : SchemesCurvesNs520 a ψ) {b c : F →ₐ[ArtinGaloisStruct462] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] IsArtinGaloisPropPred76 AbelianVariety.schemesCurvesDef_530 in
public theorem core_arithmetic_eq_lem_5094 : IsCoreArithmeticEqPred1578 := by
  intro _ hP hL _ K F _ _ _ A a ψ g h ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, _, _, p, d, h₁, h₂, h₃, _⟩, ι, R, r₁, r₂⟩
  have up : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap ArtinGaloisStruct462 Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, h.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap ArtinGaloisStruct462 Ω).comp a) = (algebraMap ArtinGaloisStruct462 Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt matrix_linear_exists_lem_288 uniq using fun (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω) => (hL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
      (b : F →ₐ[ArtinGaloisStruct462] Ω), A.schemesCurvesDef_530 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (matrix_linear_exists_lem_288 _ b))
  refine ⟨⟨fun Ω _ _ => .of (A.points_2 ((algebraMap ArtinGaloisStruct462 Ω).comp a)), fun l => A.schemesCurvesDef_530 _ (base l), fun b => pt _ b,
    fun b c e => core_arithmetic_eq_lem_25434 h (((hL K _ A _).2.1 _ _ (matrix_linear_exists_lem_288 _ c)).2 _ (by have := matrix_linear_exists_lem_288 _ b; rwa [e] at this)), map,
    fun {Ω} _ _ b c k => ?_, ι, ?_⟩, fun n φ ν ⟨T, t₁, t₂⟩ e => ?_⟩
  · obtain ⟨l, rfl, rfl⟩ := ((hP F F).2 Ω b c).2.2 Φ i₁ i₂ p k
    refine ⟨l.comp μ, ?_, fun n x hx => ?_⟩
    · change pt Ω _ = pt Ω _ + pt Ω _
      rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
    · let _ := (i₂ : F →+* Φ).toAlgebra
      let _ := (l.comp i₂ : F →+* Ω).toAlgebra
      exact (d n x hx).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
        (LinearMap.ker_eq_bot.2 l.injective)
  · change pt F _ = -pt F _
    rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]
  · have m := ((hL K _ A _).2.2.2 F ψ _ h.1).2
    change pt F _ = n • pt F _
    rw [← uniq _ (AlgHom.id _ _) _ (m _ _ t₁), ← map_nsmul]
    exact (uniq _ ν _ (by rw [show (ν : F →+* F).comp ψ = ψ.comp φ from RingHom.ext e]; exact m _ _ t₂)).symm

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
