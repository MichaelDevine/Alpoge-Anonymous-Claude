import Proofs.Derivation.DerivationKaehlerFinrankBijective
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
open KaehlerDifferential AuxNs2369

lemma aux_lem_30848 (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R aux_sym_8586 B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing aux_sym_8586] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A aux_sym_8586] [Algebra aux_sym_8586 K] [IsScalarTower A aux_sym_8586 K] [Algebra.FormallyUnramified A aux_sym_8586]
  [Algebra R aux_sym_8586] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra aux_sym_8586 S] [IsScalarTower R aux_sym_8586 S] [Algebra S K] [IsScalarTower aux_sym_8586 S K] [IsFractionRing S K]

include A E in
theorem aux_sym_216 (M : Submonoid R) [IsLocalization M aux_sym_8586] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : AuxNs409.AuxNs257) (sub : AuxNs409.idealLocalizationDef)
    (d : Derivation R B B) (hd : IsDualising2 d) :
    Algebra.FormallySmooth aux_sym_8586 S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R aux_sym_8586 := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := aux_lem_30848 R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let aux_sym_3783 := LinearEquiv.ofBijective _ (kaehler_bijective_lem_2 R aux_sym_8586 S)
    have : Module.Finite S Ω[S⁄aux_sym_8586] := Module.Finite.equiv aux_sym_3783
    have hK : Module.finrank K Ω[K⁄aux_sym_8586] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (kaehler_bijective_lem_2 A aux_sym_8586 K)).finrank_eq]
      exact finrank_eq_lem_88 A E K hE
    obtain ⟨ω, hω⟩ := eq_of_finrank_local_ring_lem aux_sym_8586 S K hK
    obtain ⟨ω', h_step_22505⟩ := aux_sym_3783.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (aux_sym_3783 x)
      exact ⟨c, aux_sym_3783.injective (by rw [map_smul, h_step_22505, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, aux_sym_8036⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, h_step_41229⟩ := aux_sym_383 R B S _ d₁
    obtain ⟨D₂, h_step_1551⟩ := aux_sym_383 R B S _ d₂
    apply aux_sym_8036
    have := aux_lem_137 R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [h_step_41229, h_step_41229, h_step_1551, h_step_1551] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, aux_sym_4595⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := aux_sym_4595.isStandardSmooth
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

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs3286
