import Proofs.SchemesCurves.SchemesCurvesNs474Bij36
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
open KaehlerDifferential SmoothCurve

lemma SchemesCurvesStruct270 (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R CoreArithmeticNs3162 B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing CoreArithmeticNs3162] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A CoreArithmeticNs3162] [Algebra CoreArithmeticNs3162 K] [IsScalarTower A CoreArithmeticNs3162 K] [Algebra.FormallyUnramified A CoreArithmeticNs3162]
  [Algebra R CoreArithmeticNs3162] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra CoreArithmeticNs3162 S] [IsScalarTower R CoreArithmeticNs3162 S] [Algebra S K] [IsScalarTower CoreArithmeticNs3162 S K] [IsFractionRing S K]

include A E in
theorem matrix_linear_prop_of_matrix_lem (M : Submonoid R) [IsLocalization M CoreArithmeticNs3162] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : AbelianHeightsStateNs.ConvexMeasureNs60) (sub : AbelianHeightsStateNs.IsIdealPrimeExistsPred)
    (d : Derivation R B B) (hd : IsDualising d) :
    Algebra.FormallySmooth CoreArithmeticNs3162 S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R CoreArithmeticNs3162 := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := SchemesCurvesStruct270 R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let coreArithmeticDef_1016 := LinearEquiv.ofBijective _ (bij_prop_lem_36 R CoreArithmeticNs3162 S)
    have : Module.Finite S Ω[S⁄CoreArithmeticNs3162] := Module.Finite.equiv coreArithmeticDef_1016
    have hK : Module.finrank K Ω[K⁄CoreArithmeticNs3162] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (bij_prop_lem_36 A CoreArithmeticNs3162 K)).finrank_eq]
      exact finrank_eq_lem_346 A E K hE
    obtain ⟨ω, hω⟩ := schemes_curves_eq_of_finrank_lem_2 CoreArithmeticNs3162 S K hK
    obtain ⟨ω', h_step_hyp_25444⟩ := coreArithmeticDef_1016.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (coreArithmeticDef_1016 x)
      exact ⟨c, coreArithmeticDef_1016.injective (by rw [map_smul, h_step_hyp_25444, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, coeff_ne_zero_of_val_lem⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, h_le_hyp_11480⟩ := extend_2 R B S _ d₁
    obtain ⟨D₂, h_le_hyp_440⟩ := extend_2 R B S _ d₂
    apply coeff_ne_zero_of_val_lem
    have := core_arithmetic_eq_lem_76 R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [h_le_hyp_11480, h_le_hyp_11480, h_le_hyp_440, h_le_hyp_440] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
