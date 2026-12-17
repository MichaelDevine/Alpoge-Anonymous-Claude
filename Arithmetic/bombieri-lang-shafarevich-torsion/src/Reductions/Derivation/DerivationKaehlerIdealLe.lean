import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationKaehlerLinearMap

universe u v w

namespace AuxNs6572

variable {k : Type u} {S : Type v} {S' : Type w}

theorem ideal_le_lem_29 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealDef_67 k J) ≤
      idealDef_67 k (Ideal.map (algebraMap S S') J) := by
  rw [Ideal.map_le_iff_le_comap, derivation_iff_of_ideal_lem]
  constructor
  · intro x hx
    refine Ideal.mem_comap.mpr ?_
    exact le_of_ideal_lem_43 k _ (Ideal.mem_map_of_mem (algebraMap S S') hx)
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h := mem_of_derivation_ideal_lem_9 k (Ideal.map (algebraMap S S') J)
      (D.derivationLocalizationSubmonoidDef (S' := S') M) (Ideal.mem_map_of_mem (algebraMap S S') hx)
    rwa [Derivation.alg_hom_eq_of_derivation_localization_lem_2] at h

private theorem ideal_alg_hom_mem_of_derivation_lem [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S)
    (D : Derivation k S' S') {a : S} (ha : a ∈ J) :
    D (algebraMap S S' a) ∈ Ideal.map (algebraMap S S') (idealDef_67 k J) := by
  obtain ⟨m, D₀, hm⟩ := Derivation.derivation_alg_hom_eq_of_kaehler_lem_2 (R := k) M D
  refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp ?_
  rw [hm a]
  exact Ideal.mem_map_of_mem _ (mem_of_derivation_ideal_lem_9 k J D₀ ha)

theorem ideal_le_lem_40 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    idealDef_67 k (Ideal.map (algebraMap S S') J) ≤
      Ideal.map (algebraMap S S') (idealDef_67 k J) := by
  rw [derivation_iff_of_ideal_lem]
  refine ⟨Ideal.map_mono (le_of_ideal_lem_43 k J), ?_⟩
  intro D x hx
  rw [IsLocalization.mem_map_algebraMap_iff M S'] at hx
  obtain ⟨⟨a, m⟩, hax⟩ := hx
  have h1 : D (x * algebraMap S S' (m : S)) = D (algebraMap S S' (a : S)) := by rw [hax]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA : D (algebraMap S S' (a : S)) ∈ Ideal.map (algebraMap S S') (idealDef_67 k J) :=
    ideal_alg_hom_mem_of_derivation_lem M J D a.2
  have h_step_35617 : algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) ∈
      Ideal.map (algebraMap S S') (idealDef_67 k J) := Ideal.mul_mem_left _ _ hA
  have h_step_8116 : algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) ∈
      Ideal.map (algebraMap S S') (idealDef_67 k J) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (le_of_ideal_lem_43 k J a.2))
  have h3 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) ∈
      Ideal.map (algebraMap S S') (idealDef_67 k J) := by
    have h2 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) =
        algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) -
          algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) := by
      linear_combination (algebraMap S S' (m : S)) * h1 - (D (algebraMap S S' (m : S))) * hax
    rw [h2]
    exact sub_mem h_step_35617 h_step_8116
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp
    ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp h3)

theorem ideal_eq_lem_30 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealDef_67 k J) = idealDef_67 k (Ideal.map (algebraMap S S') J) :=
  le_antisymm (ideal_le_lem_29 M J) (ideal_le_lem_40 M J)

theorem ideal_lem_20 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealDef_43 k r J) =
      idealDef_43 k r (Ideal.map (algebraMap S S') J) := by
  induction r with
  | zero => rw [eq_of_ideal_lem_76, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29, ← ih, ideal_eq_lem_30 M]

theorem ideal_alg_hom_eq_of_kaehler_lem [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealDef_67 k J) = idealDef_67 k (Ideal.map (algebraMap S S') J) :=
  ideal_eq_lem_30 (Submonoid.powers g) J

theorem ideal_alg_hom_of_kaehler_lem [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealDef_43 k r J) =
      idealDef_43 k r (Ideal.map (algebraMap S S') J) :=
  ideal_lem_20 (Submonoid.powers g) r J

end AuxNs6572
