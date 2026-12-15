import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.DerivationSchemesCurves930

universe u v w

namespace SchemesCurvesNs936

variable {k : Type u} {S : Type v} {S' : Type w}

theorem ideal_le_lem_82 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealIdealDef_28 k J) ≤
      idealIdealDef_28 k (Ideal.map (algebraMap S S') J) := by
  rw [Ideal.map_le_iff_le_comap, schemes_curves_mem_of_ideal_lem_114]
  constructor
  · intro x hx
    refine Ideal.mem_comap.mpr ?_
    exact schemes_curves_le_of_ideal_lem_54 k _ (Ideal.mem_map_of_mem (algebraMap S S') hx)
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h := schemes_curves_mem_of_ideal_lem_52 k (Ideal.map (algebraMap S S') J)
      (D.schemesCurvesDef_26 (S' := S') M) (Ideal.mem_map_of_mem (algebraMap S S') hx)
    rwa [Derivation.schemes_curves_prop_lem_58] at h

private theorem ideal_mem_lem_212 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S)
    (D : Derivation k S' S') {a : S} (ha : a ∈ J) :
    D (algebraMap S S' a) ∈ Ideal.map (algebraMap S S') (idealIdealDef_28 k J) := by
  obtain ⟨m, D₀, hm⟩ := Derivation.schemes_curves_eq_lem_1736 (R := k) M D
  refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp ?_
  rw [hm a]
  exact Ideal.mem_map_of_mem _ (schemes_curves_mem_of_ideal_lem_52 k J D₀ ha)

theorem ideal_le_lem_118 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    idealIdealDef_28 k (Ideal.map (algebraMap S S') J) ≤
      Ideal.map (algebraMap S S') (idealIdealDef_28 k J) := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J), ?_⟩
  intro D x hx
  rw [IsLocalization.mem_map_algebraMap_iff M S'] at hx
  obtain ⟨⟨a, m⟩, hax⟩ := hx
  have h1 : D (x * algebraMap S S' (m : S)) = D (algebraMap S S' (a : S)) := by rw [hax]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA : D (algebraMap S S' (a : S)) ∈ Ideal.map (algebraMap S S') (idealIdealDef_28 k J) :=
    ideal_mem_lem_212 M J D a.2
  have h_mem_hyp_2744 : algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) ∈
      Ideal.map (algebraMap S S') (idealIdealDef_28 k J) := Ideal.mul_mem_left _ _ hA
  have h_mem_hyp_668 : algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) ∈
      Ideal.map (algebraMap S S') (idealIdealDef_28 k J) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (schemes_curves_le_of_ideal_lem_54 k J a.2))
  have h3 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) ∈
      Ideal.map (algebraMap S S') (idealIdealDef_28 k J) := by
    have h2 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) =
        algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) -
          algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) := by
      linear_combination (algebraMap S S' (m : S)) * h1 - (D (algebraMap S S' (m : S))) * hax
    rw [h2]
    exact sub_mem h_mem_hyp_2744 h_mem_hyp_668
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp
    ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp h3)

theorem schemes_curves_prop_of_mvpoly_poly_lem_40 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealIdealDef_28 k J) = idealIdealDef_28 k (Ideal.map (algebraMap S S') J) :=
  le_antisymm (ideal_le_lem_82 M J) (ideal_le_lem_118 M J)

theorem schemes_curves_prop_of_mvpoly_poly_lem_66 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealAbsDef_12 k r J) =
      idealAbsDef_12 k r (Ideal.map (algebraMap S S') J) := by
  induction r with
  | zero => rw [schemes_curves_eq_of_ideal_lem_372, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148, ← ih, schemes_curves_prop_of_mvpoly_poly_lem_40 M]

theorem ideal_eq_lem_224 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealIdealDef_28 k J) = idealIdealDef_28 k (Ideal.map (algebraMap S S') J) :=
  schemes_curves_prop_of_mvpoly_poly_lem_40 (Submonoid.powers g) J

theorem ideal_eq_lem_12 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (idealAbsDef_12 k r J) =
      idealAbsDef_12 k r (Ideal.map (algebraMap S S') J) :=
  schemes_curves_prop_of_mvpoly_poly_lem_66 (Submonoid.powers g) r J

end SchemesCurvesNs936
