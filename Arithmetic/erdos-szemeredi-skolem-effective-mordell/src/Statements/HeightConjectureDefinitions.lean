import Statements.HeightConjecture
import Proofs.ArtinGalois.SemiabelianArtinGaloisStruct584

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace AbelianHeightsNs46
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.Arithmetic2.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev abelianHeightsDef_120 {F : Type} [Field F] (A : _root_.Arithmetic2.AbelianHeights.AbelianVariety F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.Arithmetic2.AbelianHeights.AbelianHeightsNs168 L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.Arithmetic2.AbelianHeights.AbelianHeightsNs168 L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs618 (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev abelianHeightsDef_148 {L : Type} [Field L] {A : _root_.Arithmetic2.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs618 A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (abelianHeightsDef_120 A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.Arithmetic2.AbelianHeights.AbelianHeightsNs168 K (toA A).SchemesCurvesStruct8 (toA A).dim := (toM m :)

abbrev primeSumZmodDef_2 {K : Type} [Field K] {A : _root_.Arithmetic2.AbelianHeights.AbelianVariety K}
    (m : _root_.Arithmetic2.AbelianHeights.AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (abelianHeightsDef_120 A).functionField (abelianHeightsDef_120 A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, abelianHeightsDef_120 (toA A) = A) ∧
    ∀ A : _root_.Arithmetic2.AbelianHeights.AbelianVariety F, toA (abelianHeightsDef_120 A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_rfl_bridge :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.Arithmetic2.AbelianHeights.IsCompositum ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.Arithmetic2.AbelianHeights.AbelianVariety.IsInertiaAt ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.Arithmetic2.AbelianHeights.Neron.RegularOn ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.Arithmetic2.AbelianHeights.Neron.IsSmoothPlace ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.Arithmetic2.AbelianHeights.Neron.smoothMultipliers ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.Arithmetic2.AbelianHeights.Neron.Eventually2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.Arithmetic2.AbelianHeights.Semiabelian.splitTorus ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.Arithmetic2.AbelianHeights.Semiabelian.IsTorus :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mvpoly_poly_eq_lem_416 {k : Type} [Field k] (G : _root_.Arithmetic2.AbelianHeights.Semiabelian.ArtinGaloisStruct584 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.Arithmetic2.AbelianHeights.Semiabelian.IsSemiabelian G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, abelianHeightsDef_120 B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.Arithmetic2.AbelianHeights.Semiabelian.ArtinGaloisStruct584 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.Arithmetic2.AbelianHeights.Semiabelian.HasSemiabelianComponent G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (mvpoly_poly_eq_lem_416 G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (mvpoly_poly_eq_lem_416 G₀).2 h₂⟩

theorem abelian_heights_prop_lem_58 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.Arithmetic2.AbelianHeights.Semiabelian.IsSurjExistsPred8 (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem abelian_heights_prop_lem_420 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.Arithmetic2.AbelianHeights.AbelianVariety k}
    (N : _root_.Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs618 A R) (h : _root_.Arithmetic2.AbelianHeights.Semiabelian.IsSurjExistsPred8 N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (abelianHeightsDef_148 N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.Arithmetic2.AbelianHeights.Semiabelian.StableHeightWith C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (abelianHeightsDef_120 A) S hS (primeSumZmodDef_2 m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem schemes_curves_eq_of_scheme_lem_168 (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.Arithmetic2.AbelianHeights.Dual.StableNeronHeightWith C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (abelianHeightsDef_120 A) S hS (primeSumZmodDef_2 m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (abelianHeightsDef_120 A') alg hc (abelianHeightsDef_148 N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.Arithmetic2.AbelianHeights.Semiabelian.DegreeIsStable := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (abelianHeightsDef_120 A) (primeSumZmodDef_2 m) b (abelianHeightsDef_120 A') alg hm hc (abelianHeightsDef_148 G) (abelianHeightsDef_148 N) (abelian_heights_prop_lem_420 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg abelianHeightsDef_148 x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (abelian_heights_prop_lem_58 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.Arithmetic2.AbelianHeights.Semiabelian.SlopeSharp := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨abelianHeightsDef_120 A, S, primeSumZmodDef_2 m, H⟩

theorem core_arithmetic_eq_lem_17024 : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.Arithmetic2.AbelianHeights.Dual.AllVarietiesOccurInFamilies := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (abelianHeightsDef_120 A)
    exact ⟨hS, toF m, hm, fun m' => H (primeSumZmodDef_2 m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, primeSumZmodDef_2 m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.Arithmetic2.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.Arithmetic2.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.Arithmetic2.AbelianHeights.Semiabelian.DegreeIsStable ∧ _root_.Arithmetic2.AbelianHeights.Semiabelian.SlopeSharp ∧
    _root_.Arithmetic2.AbelianHeights.Dual.AllVarietiesOccurInFamilies) :=
  and_congr (height _) (and_congr (schemes_curves_eq_of_scheme_lem_168 _) (and_congr degree (and_congr slope core_arithmetic_eq_lem_17024)))

end AbelianHeightsNs46
end
