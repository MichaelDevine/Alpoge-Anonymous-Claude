module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties

open AlgebraicGeometry IsLocalRing Topology

namespace SchemesCurvesNs578

variable {K S : Type} [Field K] [CommRing S] [IsLocalRing S] (O : ValuationSubring K) (ψ : S →+* K)

omit [IsLocalRing S] in
private lemma val_eq_lem_314 (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) :
    O.valuation (ψ s) = 1 := by
  obtain ⟨u, rfl⟩ := hs
  have h1 : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  have hu : IsUnit (⟨ψ u, hψ _⟩ : O) := IsUnit.of_mul_eq_one (⟨ψ ↑u⁻¹, hψ _⟩ : O) (Subtype.ext h1)
  exact (O.valuation_eq_one_iff _).mp hu

private def schemesCurvesDef_582 (hψ : ∀ s, ψ s ∈ O) : Subring K where
  carrier := {y | ∃ s : S, ∃ c : K, O.valuation c < 1 ∧ y = ψ s + c}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
    refine ⟨s + s', c + c', (O.valuation.map_add c c').trans_lt (max_lt hc hc'), ?_⟩
    rw [map_add]; ring
  neg_mem' := by
    rintro _ ⟨s, c, hc, rfl⟩
    exact ⟨-s, -c, by rwa [Valuation.map_neg], by rw [map_neg]; ring⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
    refine ⟨s * s', ψ s * c' + c * ψ s' + c * c', ?_, by rw [map_mul]; ring⟩
    have h1 : ∀ t : S, ∀ d : K, O.valuation d < 1 → O.valuation (ψ t * d) < 1 := fun t d hd ↦ by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ t))).trans_lt hd
    refine (O.valuation.map_add _ _).trans_lt (max_lt ((O.valuation.map_add _ _).trans_lt
      (max_lt (h1 s c' hc') ?_)) ?_)
    · rw [mul_comm]; exact h1 s' c hc
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hc.le).trans_lt hc'

omit [IsLocalRing S] in
private lemma schemes_curves_prop_of_val_lem_4 (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) {c : K}
    (hc : O.valuation c < 1) (hy : ψ s + c ∈ schemesCurvesDef_582 O ψ hψ) :
    IsUnit (⟨ψ s + c, hy⟩ : schemesCurvesDef_582 O ψ hψ) := by
  obtain ⟨u, rfl⟩ := hs
  have hu : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  set d := ψ ↑u⁻¹ * c with hd
  have h_eq_hyp_6104 : O.valuation d < 1 := by
    rw [hd, map_mul, val_eq_lem_314 O ψ hψ (Units.isUnit _), one_mul]; exact hc
  have hv1 : O.valuation (1 + d) = 1 := O.valuation.map_one_add_of_lt h_eq_hyp_6104
  have coeff_ne_zero_of_val_lem : (1 + d) ≠ 0 := by
    intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have hmem : ψ ↑u⁻¹ * (1 + d)⁻¹ ∈ schemesCurvesDef_582 O ψ hψ := by
    refine ⟨↑u⁻¹, -(ψ ↑u⁻¹ * d * (1 + d)⁻¹), ?_, ?_⟩
    · rw [Valuation.map_neg, map_mul, map_mul, map_inv₀, hv1, inv_one, mul_one,
        val_eq_lem_314 O ψ hψ (Units.isUnit _), one_mul]
      exact h_eq_hyp_6104
    · field_simp
      ring
  refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
  change (ψ u + c) * (ψ ↑u⁻¹ * (1 + d)⁻¹) = 1
  have : ψ u + c = ψ u * (1 + d) := by rw [hd, mul_add, ← mul_assoc, hu]; ring
  rw [this, mul_mul_mul_comm, hu, one_mul, mul_inv_cancel₀ coeff_ne_zero_of_val_lem]

private lemma schemes_curves_eq_lem_738 (hψ : ∀ s, ψ s ∈ O) : IsLocalRing (schemesCurvesDef_582 O ψ hψ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨s, c, hc, rfl⟩ := hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self s with hs | hs
  · exact Or.inl (schemes_curves_prop_of_val_lem_4 O ψ hψ hs hc _)
  · right
    have hc' : O.valuation (-c) < 1 := by rwa [Valuation.map_neg]
    have hmem : ψ (1 - s) + -c ∈ schemesCurvesDef_582 O ψ hψ := ⟨1 - s, -c, hc', rfl⟩
    convert schemes_curves_prop_of_val_lem_4 O ψ hψ hs hc' hmem using 1
    apply Subtype.ext
    change 1 - (ψ s + c) = ψ (1 - s) + -c
    rw [map_sub, map_one]; ring

private theorem schemes_curves_exists_lem_280 (hψ : ∀ s, ψ s ∈ O) : ∃ O' ≤ O, Dominates O' ψ := by
  have := schemes_curves_eq_lem_738 O ψ hψ
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk (schemesCurvesDef_582 O ψ hψ)).exists_le_valuationSubring
  have hR : ∀ y ∈ schemesCurvesDef_582 O ψ hψ, y ∈ O := by
    rintro _ ⟨s, c, hc, rfl⟩
    exact O.add_mem _ _ (hψ s) ((O.valuation_le_one_iff c).mp hc.le)
  have hunit : ∀ y (hy : y ∈ schemesCurvesDef_582 O ψ hψ), y ∈ B.toLocalSubring.toSubring →
      IsUnit (⟨y, hle hy⟩ : B.toLocalSubring.toSubring) → ∃ r ∈ schemesCurvesDef_582 O ψ hψ, y * r = 1 := by
    intro y hy _ hu
    have hu' : IsUnit (⟨y, hy⟩ : schemesCurvesDef_582 O ψ hψ) :=
      (hloc.map_nonunit (a := ⟨y, hy⟩) hu)
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hu'
    exact ⟨r.1, r.2, congrArg Subtype.val hr⟩
  refine ⟨B, ?_, fun a ↦ hle ⟨a, 0, by simp, by simp⟩, fun a ha ↦ ?_⟩
  · intro x hx
    by_contra h_eq_hyp_5250
    have hinv := (O.mem_or_inv_mem x).resolve_left h_eq_hyp_5250
    have hx0 : x ≠ 0 := by rintro rfl; exact h_eq_hyp_5250 O.zero_mem
    have hlt : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hinv) fun h ↦ h_eq_hyp_5250 ?_
      rw [map_inv₀, inv_eq_one] at h
      exact (O.valuation_le_one_iff x).mp h.le
    have hy : x⁻¹ ∈ schemesCurvesDef_582 O ψ hψ := ⟨0, x⁻¹, hlt, by simp⟩
    have combinatoricsGraphDef_132 : IsUnit (⟨x⁻¹, hle hy⟩ : B.toLocalSubring.toSubring) :=
      IsUnit.of_mul_eq_one ⟨x, hx⟩ (Subtype.ext (inv_mul_cancel₀ hx0))
    obtain ⟨r, hr, hxr⟩ := hunit _ hy (hle hy) combinatoricsGraphDef_132
    have : r = x := by rw [← one_mul r, ← mul_inv_cancel₀ hx0, mul_assoc, hxr, mul_one]
    exact h_eq_hyp_5250 (this ▸ hR r hr)
  · have hy : ψ a ∈ schemesCurvesDef_582 O ψ hψ := ⟨a, 0, by simp, by simp⟩
    have hB : ψ a ∈ B := hle hy
    have := (B.valuation_lt_one_iff ⟨ψ a, hB⟩).mp
    refine this fun hu ↦ ?_
    obtain ⟨_, ⟨s, c, hc, rfl⟩, hr⟩ := hunit _ hy (hle hy) hu
    have h1 : IsUnit (1 - a * s) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right _ _ ha)
    have h2 := val_eq_lem_314 O ψ hψ h1
    have h3 : ψ (1 - a * s) = ψ a * c := by
      rw [map_sub, map_one, map_mul, ← hr]; ring
    rw [h3, map_mul] at h2
    have : O.valuation (ψ a) * O.valuation c < 1 :=
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ a))).trans_lt hc
    exact this.ne h2

end SchemesCurvesNs578

open SchemesCurvesNs578 in
theorem schemes_curves_eq_lem_750 : SchemesCurvesNs578 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have hU : IsAffineOpen U.1 := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  set g := (V.X.germToFunctionField U.1).hom with h_step_hyp_44526
  have hg : ∀ a, g a ∈ O := fun a ↦ hO _ fun x hx ↦
    ⟨V.X.presheaf.germ U.1 x hx a, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx a⟩
  let P : PrimeSpectrum Γ(V.X, U.1) :=
    ⟨Ideal.comap (g.codRestrict O hg) (maximalIdeal O), Ideal.comap_isPrime _ _⟩
  have : JacobsonSpace V.X := LocallyOfFiniteType.jacobsonSpace V.toBase
  have h_eq_hyp_6392 : hU.fromSpec P ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨P, rfl⟩
  have hlc : IsLocallyClosed (closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U.1, closure _, U.1.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x, ⟨polynomial_rings_eq_lem_148, hxU⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X))
    ⟨hU.fromSpec P, subset_closure (Set.mem_singleton _), h_eq_hyp_6392⟩ hlc
  have h_eq_hyp_1782 := hxU
  rw [← hU.range_fromSpec] at h_eq_hyp_1782
  obtain ⟨Q, rfl⟩ := h_eq_hyp_1782
  have hPQ : P.asIdeal ≤ Q.asIdeal := (PrimeSpectrum.le_iff_specializes P Q).mpr
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr polynomial_rings_eq_lem_148))
  refine ⟨hU.fromSpec Q, hxU, hx, schemes_curves_exists_lem_280 O _ fun z ↦ ?_⟩
  have := Q.isPrime
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨hU.fromSpec Q, hxU⟩
  have : IsLocalization.AtPrime (V.X.presheaf.stalk (hU.fromSpec Q)) Q.asIdeal :=
    hU.isLocalization_stalk' Q hxU
  have hcomp : ∀ f : Γ(V.X, U.1), algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (algebraMap Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) f) = g f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxU f
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl z
  have hs : s.1 ∉ P.asIdeal := fun h ↦ s.2 (hPQ h)
  have hu : IsUnit (⟨g s, hg s⟩ : O) := by
    by_contra h
    exact hs (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have hw' : g s * w.1 = 1 := congrArg Subtype.val hw
  have key := congrArg (algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K)
    (IsLocalization.mk'_spec (V.X.presheaf.stalk (hU.fromSpec Q)) a s)
  rw [map_mul, hcomp, hcomp] at key
  have zmodDef_48 : algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (IsLocalization.mk' (V.X.presheaf.stalk (hU.fromSpec Q)) a s) = g a * w := by
    rw [← key, mul_assoc, hw', mul_one]
  rw [zmodDef_48]
  exact O.mul_mem _ _ (hg a) w.2


end Arithmetic2.CompleteVarieties
