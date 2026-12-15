module
public import Proofs.CoreArithmetic.AbelianHeightsNs170CoreArithmeticEq
public import Proofs.AbelianHeights.AbelianHeightsNs170AbelianHeightsExists
public import Proofs.AbelianHeights.AbelianHeightsNs170PrimeSpectrumIdeal
public import Proofs.AbelianHeights.AbelianHeightsNs170AbelianHeightsEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs170

open Polynomial IsLocalRing WeierstrassCurve

section Count

variable {F : Type*} [Field F]

theorem abelian_heights_iff_lem_126 (C : VariableChange F) (V : WeierstrassCurve F) (x y : F) :
    (C • V).toAffine.Equation x y ↔ V.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

def abelianHeightsDef_530 (C : VariableChange F) : F × F ≃ F × F where
  toFun z := ((C.u : F) ^ 2 * z.1 + C.r, (C.u : F) ^ 3 * z.2 + (C.u : F) ^ 2 * C.s * z.1 + C.t)
  invFun z := ((z.1 - C.r) / (C.u : F) ^ 2,
    (z.2 - C.t - C.s * (z.1 - C.r)) / (C.u : F) ^ 3)
  left_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
  right_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring

theorem card_eq_lem_562 (C : VariableChange F) (V : WeierstrassCurve F) :
    Nat.card {z : F × F // (C • V).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} :=
  Nat.card_congr <| (abelianHeightsDef_530 C).subtypeEquiv fun z ↦ abelian_heights_iff_lem_126 C V z.1 z.2

theorem card_eq_lem_126 {F' : Type*} [Field F'] (f : F ≃+* F') (V : WeierstrassCurve F) :
    Nat.card {z : F' × F' // (V.map (f : F →+* F')).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} := by
  refine (Nat.card_congr <| (f.toEquiv.prodCongr f.toEquiv).subtypeEquiv fun z ↦ ?_).symm
  exact (Affine.map_equation V f.injective z.1 z.2).symm

theorem card_eq_lem_452 [Finite F] (V : WeierstrassCurve F) (hV : V.Δ ≠ 0) :
    Nat.card V.toAffine.Point = Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} + 1 := by
  have e : V.toAffine.Point ≃ Option {z : F × F // V.toAffine.Equation z.1 z.2} :=
    (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm.trans
      ((Affine.nonsingularPointEquivSubtype (W' := V.toAffine) (p := fun _ ↦ True) trivial).trans
        (Equiv.optionCongr (Equiv.subtypeEquivRight fun z ↦ by
          simp [Affine.equation_iff_nonsingular_of_Δ_ne_zero hV])))
  rw [Nat.card_congr e, Finite.card_option]

end Count

section Local

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

theorem abelian_heights_eq_lem_1088 (W : WeierstrassCurve ℤ) :
    (W.map (algebraMap ℤ R)).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem artin_galois_prop_lem_536 (W : WeierstrassCurve ℤ) : IsIntegral R (W.map (algebraMap ℤ K)) :=
  ⟨⟨W.map (algebraMap ℤ R), (abelian_heights_eq_lem_1088 R W).symm⟩⟩

theorem abelian_heights_eq_lem_574 [IsFractionRing R K] (W : WeierstrassCurve ℤ)
    [IsIntegral R (W.map (algebraMap ℤ K))] :
    integralModel R (W.map (algebraMap ℤ K)) = W.map (algebraMap ℤ R) := by
  have h := (baseChange_integralModel_eq R (W.map (algebraMap ℤ K))).trans
    (abelian_heights_eq_lem_1088 R W).symm
  have inj := IsFractionRing.injective R K
  ext
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₁ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₂ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₃ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₄ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₆ h)

end Local

section Local

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem zmod_eq_lem_148 (W : WeierstrassCurve ℤ) [IsMinimal R (W.map (algebraMap ℤ K))] {p : ℕ}
    (g : ZMod p →+* ResidueField R) :
    (W.map (algebraMap ℤ K)).reduction R = (W.map (Int.castRingHom (ZMod p))).map g := by
  rw [reduction, abelian_heights_eq_lem_574, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem abelian_heights_iff_lem_132 (V : WeierstrassCurve K) [IsMinimal R V]
    (hg : ¬ V.HasGoodReduction R) :
    V.HasMultiplicativeReduction R ↔ (V.reduction R).c₄ ≠ 0 := by
  have hle (x : R) : valuation K (maximalIdeal R) (algebraMap R K x) ≤ 1 :=
    valuation_le_one _ _
  have hΔ : valuation K (maximalIdeal R) V.Δ < 1 := by
    rw [← integralModel_Δ_eq R V]
    refine lt_of_le_of_ne (hle _) fun h ↦ hg ⟨?_⟩
    rw [← integralModel_Δ_eq R V, h]
  rw [hasMultiplicativeReduction_iff, ← integralModel_c₄_eq R V]
  simp only [reduction, map_c₄, ne_eq, residue_eq_zero_iff, ‹IsMinimal R V›, hΔ, true_and]
  have key : ¬ valuation K (maximalIdeal R) (algebraMap R K (integralModel R V).c₄) < 1 ↔
      (integralModel R V).c₄ ∉ IsLocalRing.maximalIdeal R :=
    not_iff_not.mpr <| valuation_lt_one_iff_mem _ _
  rw [← key]
  exact ⟨fun h ↦ by rw [h]; exact lt_irrefl 1, fun h ↦ le_antisymm (hle _) (not_lt.1 h)⟩

theorem abelian_heights_iff_lem_22 (V : WeierstrassCurve K) [IsMinimal R V] :
    V.HasSplitMultiplicativeReduction R ↔ V.HasMultiplicativeReduction R ∧
      (C (V.reduction R).c₄ * X ^ 2 + C ((V.reduction R).a₁ * (V.reduction R).c₄) * X -
        C (54 * (V.reduction R).b₆ - 3 * (V.reduction R).b₂ * (V.reduction R).b₄ +
          (V.reduction R).a₂ * (V.reduction R).c₄)).Splits := by
  rw [hasSplitMultiplicativeReduction_iff]
  simp [reduction, ResidueField.algebraMap_eq, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, map_c₄, map_b₂, map_b₄, map_b₆, map_a₁, map_a₂,
    map_ofNat]
  exact ⟨fun ⟨h, s⟩ ↦ ⟨h, s⟩, fun ⟨h, s⟩ ↦ ⟨h, s⟩⟩

end Local

section h_step_hyp_46848

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

theorem poly_eq_of_prime_card_lem (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (ResidueField R) = p) [IsMinimal R (W.map (algebraMap ℤ K))] :
    (W.map (algebraMap ℤ K)).localPolynomial R =
      1 - C (cardZmodDef W p) * X + C (abelianHeightsDef_278 W p * p) * X ^ 2 := by
  classical
  have := Fact.mk hp
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let := Fintype.ofFinite (ResidueField R)
  have : CharP (ResidueField R) p :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hcard])
  set g := ZMod.castHom (dvd_refl p) (ResidueField R)
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨g.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  set MatrixLinearNs360 := W.map (algebraMap ℤ K)
  have : MatrixLinearNs360.IsElliptic := ⟨by
    rw [map_Δ]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (algebraMap ℤ K).injective_int).2 hΔ)⟩
  obtain ⟨⟨ConvexMeasureNs1758, h_step_hyp_35444⟩, -, -⟩ := abelian_heights_iff_lem_112 R MatrixLinearNs360
  have hV := zmod_eq_lem_148 R (K := K) W g
  set LinearRecurrenceNs162 := (MatrixLinearNs360.minimal R).reduction R
  have hN : Nat.card {z : ResidueField R × ResidueField R // LinearRecurrenceNs162.toAffine.Equation z.1 z.2} =
      Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := by
    rw [h_step_hyp_35444, card_eq_lem_562, hV]
    exact card_eq_lem_126 (RingEquiv.ofBijective g hg) _
  have matrix_linear_mem_lem_1702 : cardZmodDef W p = p - Nat.card {z : ZMod p × ZMod p //
      (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := rfl
  have hdvd : (p : ℤ) ∣ W.Δ ↔ LinearRecurrenceNs162.Δ = 0 := by
    rw [h_step_hyp_35444, variableChange_Δ, hV, map_Δ, mul_eq_zero, or_iff_right (pow_ne_zero _ (by simp)),
      map_eq_zero_iff g hg.1, map_Δ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [localPolynomial]
  split_ifs with h1 h2 h3
  · have h_step_hyp_55418 : LinearRecurrenceNs162.Δ ≠ 0 :=
      ((hasGoodReduction_iff_isElliptic_reduction (R := R)).1 h1).isUnit.ne_zero
    rw [card_eq_lem_452 _ h_step_hyp_55418, hN, hcard, matrix_linear_mem_lem_1702, abelianHeightsDef_278, ite_eq_right (mt hdvd.1 h_step_hyp_55418),
      one_mul, show ((p : ℕ) : ℤ) + 1 - ((Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} + 1 : ℕ) : ℤ) =
        p - Nat.card {z : ZMod p × ZMod p //
          (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} by push_cast; ring]
  all_goals
    have h_le_hyp_10234 : LinearRecurrenceNs162.Δ = 0 := by
      by_contra h
      exact h1 ((hasGoodReduction_iff_isElliptic_reduction (R := R)).2 ⟨isUnit_iff_ne_zero.2 h⟩)
    have h_step_hyp_58940 : abelianHeightsDef_278 W p = 0 := by rw [abelianHeightsDef_278, ite_eq_left (hdvd.2 h_le_hyp_10234)]
    have h_card_hyp_132 := card_eq_zero_lem_2 LinearRecurrenceNs162 h_le_hyp_10234
    rw [hN, ← Nat.card_eq_fintype_card, hcard] at h_card_hyp_132
    have hm := abelian_heights_iff_lem_132 R (MatrixLinearNs360.minimal R) h1
    have hs := abelian_heights_iff_lem_22 R (MatrixLinearNs360.minimal R)
    rw [h_step_hyp_58940, zero_mul, map_zero, zero_mul, add_zero]
  · obtain ⟨hm', mvpoly_poly_submodule_exists_lem_6⟩ := hs.1 h2
    have hc := hm.1 hm'
    rw [ite_eq_right hc, ite_eq_left mvpoly_poly_submodule_exists_lem_6] at h_card_hyp_132
    rw [show cardZmodDef W p = 1 by rw [matrix_linear_mem_lem_1702]; linarith, map_one, one_mul]
  · have hc := hm.1 h3
    have mvpoly_poly_submodule_exists_lem_6 : ¬ _ := fun mvpoly_poly_submodule_exists_lem_6 ↦ h2 (hs.2 ⟨h3, mvpoly_poly_submodule_exists_lem_6⟩)
    rw [ite_eq_right hc, ite_eq_right mvpoly_poly_submodule_exists_lem_6] at h_card_hyp_132
    rw [show cardZmodDef W p = -1 by rw [matrix_linear_mem_lem_1702]; linarith, map_neg, map_one]
    ring
  · have hc : LinearRecurrenceNs162.c₄ = 0 := not_not.1 (mt hm.2 h3)
    rw [ite_eq_left hc] at h_card_hyp_132
    rw [show cardZmodDef W p = 0 by rw [matrix_linear_mem_lem_1702]; linarith, map_zero, zero_mul, sub_zero]

end h_step_hyp_46848

section WittSubspaceWeightNs6

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

theorem card_eq_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v : ℕ) := by
  have := Fact.mk (primesEquiv v).2
  rw [Nat.card_congr ((ResidueField.mapEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem abelian_heights_eq_lem_498 (W : WeierstrassCurve ℤ) (K : Type*) [Field K] [Algebra ℚ K] :
    (W.baseChange ℚ).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

end WittSubspaceWeightNs6


end Corollaries.AbelianHeightsNs170

namespace Corollaries

open Polynomial WeierstrassCurve AbelianHeightsNs170

open IsDedekindDomain NumberField Rat.HeightOneSpectrum in
theorem prime_spectrum_eq_lem_22 : AbelianHeightsNs170 := by
  intro W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hL : (W.baseChange ℚ).LFunction = ArithmeticFunction.eulerProduct fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ArithmeticFunction.ofPowerSeries (primesEquiv v : ℕ) (PowerSeries.invOfUnit
        ((1 - C (cardZmodDef W (primesEquiv v)) * X + C (abelianHeightsDef_278 W (primesEquiv v) *
          (primesEquiv v : ℕ)) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
    rw [LFunction]
    congr 1
    funext v
    have hm := abelian_heights_prop_of_prime_spectrum_lem_54 W hΔ artin_galois_exists_of_submodule_matrix_lem v
    have : CharZero (v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
    rw [abelian_heights_eq_lem_498] at hm
    rw [localEulerFactor, localPowerSeries, card_eq_of_prime_spectrum_lem,
      abelian_heights_eq_lem_498, poly_eq_of_prime_card_lem _ W hΔ (primesEquiv v).2
        (card_eq_of_prime_spectrum_lem v)]
  rw [IsPrimeEqZeroPred6, hL]
  exact core_arithmetic_prop_of_prime_lem_96 (primesEquiv (R := 𝓞 ℚ)) (cardZmodDef W) (abelianHeightsDef_278 W)

end Corollaries
