module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408

private theorem core_arithmetic_eq_lem_25434 {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra ArtinGaloisStruct462 F]
    [Algebra ArtinGaloisStruct462 Ω] {a : K →+* ArtinGaloisStruct462} {ψ : L →+* F} (h : SchemesCurvesNs520 a ψ) {b c : F →ₐ[ArtinGaloisStruct462] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] IsArtinGaloisPropPred76 AbelianVariety.schemesCurvesDef_530 in
theorem mvpoly_poly_eq_lem_28 (k : CoreArithmeticStruct526) {K : Ground} [NumberField K] {A : AbelianVariety K} {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F]
    {ψ : A.SchemesCurvesStruct8 →+* F} {g : ℕ} {φ : F} {x : Fin g → F} (hψ : SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ)
    (r : LinearRecurrenceNs φ x) (h : IsArtinGaloisPropPred2 A (algebraMap K ArtinGaloisStruct462) ψ g) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ArtinGaloisStruct462 Φ) (i₁ i₂ μ : F →ₐ[ArtinGaloisStruct462] Φ)
      (P Q : A.points_2 ((algebraMap ArtinGaloisStruct462 Φ).comp (algebraMap K ArtinGaloisStruct462))), IsArtinGaloisPropPred150 i₁ i₂ ∧
      IsArtinGaloisPropPred76 P ((i₁ : F →+* Φ).comp ψ) ∧ IsArtinGaloisPropPred76 Q ((i₂ : F →+* Φ).comp ψ) ∧
      IsArtinGaloisPropPred76 (P + Q) ((μ : F →+* Φ).comp ψ) ∧
      (IsMatrixMatrixExistsPred26 μ i₂ φ x = IsMatrixMatrixExistsPred26 i₁ i₂ φ x ∨ IsMatrixMatrixExistsPred26 μ i₂ φ x = -IsMatrixMatrixExistsPred26 i₁ i₂ φ x) := by
  obtain ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, φ', x', p, d, h₁, h₂, h₃, h_exists_hyp_290⟩, ι, R, r₁, r₂⟩ := h
  have up : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap ArtinGaloisStruct462 Ω).comp (algebraMap K ArtinGaloisStruct462) := fun b => by
    rw [RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap ArtinGaloisStruct462 Ω).comp (algebraMap K ArtinGaloisStruct462)) =
        (algebraMap ArtinGaloisStruct462 Ω').comp (algebraMap K ArtinGaloisStruct462) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt matrix_linear_exists_lem_288 uniq using fun (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω) =>
    (k.core_arithmetic_eq_lem_4442 K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
      (b : F →ₐ[ArtinGaloisStruct462] Ω), A.schemesCurvesDef_530 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((k.core_arithmetic_eq_lem_4442 K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (matrix_linear_exists_lem_288 _ b))
  let G : PointBounds F := ⟨fun Ω _ _ => .of (A.points_2 ((algebraMap ArtinGaloisStruct462 Ω).comp (algebraMap K ArtinGaloisStruct462))),
    fun l => A.schemesCurvesDef_530 _ (base l), fun b => pt _ b,
    fun b c e => core_arithmetic_eq_lem_25434 hψ (((k.core_arithmetic_eq_lem_4442 K _ A _).2.1 _ _ (matrix_linear_exists_lem_288 _ c)).2 _ (by have := matrix_linear_exists_lem_288 _ b; rwa [e] at this)),
    map, fun {Ω} _ _ b c h_step_hyp_4668 => by
      obtain ⟨l, rfl, rfl⟩ := ((k.core_arithmetic_eq_lem_20940 F F).2 Ω b c).2.2 Φ i₁ i₂ p h_step_hyp_4668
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
  obtain ⟨s, -⟩ := (k.core_arithmetic_eq_lem_21558 K (algebraMap K ArtinGaloisStruct462)).1 w
  refine ⟨Φ, _, _, i₁, i₂, μ, P, Q, p, h₁, h₂, h₃, (k.core_arithmetic_eq_lem_2864 F G s g φ x Φ i₁ i₂ φ' x' r p h_exists_hyp_290).2.2 Φ i₁ i₂ μ p ?_⟩
  change pt Φ μ = pt Φ i₁ + pt Φ i₂
  rw [← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃]

end Arithmetic2.AbelianHeights.RelativeForm.AbelianHeightsNs98
