import Statements.HeightConjecture
import Proofs.Scheme.SchemeIntermediateFieldNumberField37

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace EventuallyCoeffNs
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev aux_sym_1392 {F : Type} [Field F] (A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.fld_143, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4412 (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev auxDef_2092 {L : Type} [Field L] {A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4412 A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (aux_sym_1392 A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.fld_16, N.aux_sym_7162, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 K (toA A).auxDef_212 (toA A).dim := (toM m :)

abbrev auxDef_7734 {K : Type} [Field K] {A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 K}
    (m : _root_.aux_sym_5167.aux_sym_6953.AuxNs1953 K A.auxDef_212 A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (aux_sym_1392 A).functionField (aux_sym_1392 A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, aux_sym_1392 (toA A) = A) ∧
    ∀ A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 F, toA (aux_sym_1392 A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem aux_eq_lem_11606 :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.aux_sym_5167.aux_sym_6953.IsCompositumInternal ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.aux_sym_5167.aux_sym_6953.AuxNs6036.AuxNs3302 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.RegularOnInternal ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.IsSmoothPlaceInternal ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.smoothMultipliers_2 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs50 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.schemeDef_175 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.IsTorus2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_sym_1933 {k : Type} [Field k] (G : _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.schemeDef_252 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.auxDef_9210 G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, aux_sym_1392 B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.schemeDef_252 k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.schemeDef_65 G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (aux_sym_1933 G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (aux_sym_1933 G₀).2 h₂⟩

theorem aux_lem_2703 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.ringHomDef_76 (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem aux_lem_18860 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.aux_sym_5167.aux_sym_6953.AuxNs6036 k}
    (N : _root_.aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4412 A R) (h : _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.ringHomDef_76 N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (auxDef_2092 N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.auxDef_7964 C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (aux_sym_1392 A) S hS (auxDef_7734 m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem aux_sym_1827 (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.aux_sym_5167.aux_sym_6953.Dual.numberFieldRingHomAlgHomDef_22 C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (aux_sym_1392 A) S hS (auxDef_7734 m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (aux_sym_1392 A') alg hc (auxDef_2092 N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.intermediateFieldNumberFieldRingHomDef_2 := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (aux_sym_1392 A) (auxDef_7734 m) b (aux_sym_1392 A') alg hm hc (auxDef_2092 G) (auxDef_2092 N) (aux_lem_18860 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg auxDef_2092 x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (aux_lem_2703 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.intermediateFieldNumberFieldFinrankDef_10 := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨aux_sym_1392 A, S, auxDef_7734 m, H⟩

theorem aux_sym_7348 : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.aux_sym_5167.aux_sym_6953.Dual.intermediateFieldNumberFieldAlgHomDef := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (aux_sym_1392 A)
    exact ⟨hS, toF m, hm, fun m' => H (auxDef_7734 m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, auxDef_7734 m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.auxDef_7964 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.aux_sym_5167.aux_sym_6953.Dual.numberFieldRingHomAlgHomDef_22 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.intermediateFieldNumberFieldRingHomDef_2 ∧ _root_.aux_sym_5167.aux_sym_6953.aux_sym_8254.intermediateFieldNumberFieldFinrankDef_10 ∧
    _root_.aux_sym_5167.aux_sym_6953.Dual.intermediateFieldNumberFieldAlgHomDef) :=
  and_congr (height _) (and_congr (aux_sym_1827 _) (and_congr degree (and_congr slope aux_sym_7348)))

end EventuallyCoeffNs
end
