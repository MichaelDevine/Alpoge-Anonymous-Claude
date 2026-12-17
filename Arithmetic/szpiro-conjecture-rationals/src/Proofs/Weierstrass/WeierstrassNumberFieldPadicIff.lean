module
public import Proofs.NumberField.NumberFieldPolyPowerSeriesEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldPadicEq
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe10
public import Proofs.Weierstrass.WeierstrassNumberFieldPolyEq2

@[expose] public section

namespace AuxNs3019.AuxNs1978

open Polynomial IsLocalRing WeierstrassCurve

section Count

variable {F : Type*} [Field F]

theorem aux_sym_7968 (C : VariableChange F) (V : WeierstrassCurve F) (x y : F) :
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

def auxDef_8470 (C : VariableChange F) : F × F ≃ F × F where
  toFun z := ((C.u : F) ^ 2 * z.1 + C.r, (C.u : F) ^ 3 * z.2 + (C.u : F) ^ 2 * C.s * z.1 + C.t)
  invFun z := ((z.1 - C.r) / (C.u : F) ^ 2,
    (z.2 - C.t - C.s * (z.1 - C.r)) / (C.u : F) ^ 3)
  left_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
  right_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring

theorem card_of_weierstrass_lem (C : VariableChange F) (V : WeierstrassCurve F) :
    Nat.card {z : F × F // (C • V).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} :=
  Nat.card_congr <| (auxDef_8470 C).subtypeEquiv fun z ↦ aux_sym_7968 C V z.1 z.2

theorem ring_hom_card_of_weierstrass_lem {F' : Type*} [Field F'] (f : F ≃+* F') (V : WeierstrassCurve F) :
    Nat.card {z : F' × F' // (V.map (f : F →+* F')).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} := by
  refine (Nat.card_congr <| (f.toEquiv.prodCongr f.toEquiv).subtypeEquiv fun z ↦ ?_).symm
  exact (Affine.map_equation V f.injective z.1 z.2).symm

theorem card_eq_of_weierstrass_lem [Finite F] (V : WeierstrassCurve F) (hV : V.Δ ≠ 0) :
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

theorem alg_hom_eq_of_weierstrass_lem_5 (W : WeierstrassCurve ℤ) :
    (W.map (algebraMap ℤ R)).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem aux_lem_5669 (W : WeierstrassCurve ℤ) : IsIntegral R (W.map (algebraMap ℤ K)) :=
  ⟨⟨W.map (algebraMap ℤ R), (alg_hom_eq_of_weierstrass_lem_5 R W).symm⟩⟩

theorem alg_hom_eq_of_weierstrass_lem_4 [IsFractionRing R K] (W : WeierstrassCurve ℤ)
    [IsIntegral R (W.map (algebraMap ℤ K))] :
    integralModel R (W.map (algebraMap ℤ K)) = W.map (algebraMap ℤ R) := by
  have h := (baseChange_integralModel_eq R (W.map (algebraMap ℤ K))).trans
    (alg_hom_eq_of_weierstrass_lem_5 R W).symm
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

theorem alg_hom_zmod_eq_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) [IsMinimal R (W.map (algebraMap ℤ K))] {p : ℕ}
    (g : ZMod p →+* ResidueField R) :
    (W.map (algebraMap ℤ K)).reduction R = (W.map (Int.castRingHom (ZMod p))).map g := by
  rw [reduction, alg_hom_eq_of_weierstrass_lem_4, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem iff_of_weierstrass_lem_6 (V : WeierstrassCurve K) [IsMinimal R V]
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

theorem iff_of_weierstrass_lem_2 (V : WeierstrassCurve K) [IsMinimal R V] :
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

section h_step_41392

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

theorem alg_hom_of_weierstrass_prime_lem (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (ResidueField R) = p) [IsMinimal R (W.map (algebraMap ℤ K))] :
    (W.map (algebraMap ℤ K)).localPolynomial R =
      1 - C (aux_sym_1277 W p) * X + C (aux_sym_3242 W p * p) * X ^ 2 := by
  classical
  have := Fact.mk hp
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let := Fintype.ofFinite (ResidueField R)
  have : CharP (ResidueField R) p :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hcard])
  set g := ZMod.castHom (dvd_refl p) (ResidueField R)
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨g.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  set aux_sym_1217 := W.map (algebraMap ℤ K)
  have : aux_sym_1217.IsElliptic := ⟨by
    rw [map_Δ]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (algebraMap ℤ K).injective_int).2 hΔ)⟩
  obtain ⟨⟨aux_sym_8690, h_step_31245⟩, -, -⟩ := weierstrass_iff_lem R aux_sym_1217
  have hV := alg_hom_zmod_eq_of_weierstrass_lem_2 R (K := K) W g
  set aux_sym_10141 := (aux_sym_1217.minimal R).reduction R
  have hN : Nat.card {z : ResidueField R × ResidueField R // aux_sym_10141.toAffine.Equation z.1 z.2} =
      Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := by
    rw [h_step_31245, card_of_weierstrass_lem, hV]
    exact ring_hom_card_of_weierstrass_lem (RingEquiv.ofBijective g hg) _
  have aux_sym_6778 : aux_sym_1277 W p = p - Nat.card {z : ZMod p × ZMod p //
      (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := rfl
  have hdvd : (p : ℤ) ∣ W.Δ ↔ aux_sym_10141.Δ = 0 := by
    rw [h_step_31245, variableChange_Δ, hV, map_Δ, mul_eq_zero, or_iff_right (pow_ne_zero _ (by simp)),
      map_eq_zero_iff g hg.1, map_Δ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [localPolynomial]
  split_ifs with h1 h2 h3
  · have h_step_49070 : aux_sym_10141.Δ ≠ 0 :=
      ((hasGoodReduction_iff_isElliptic_reduction (R := R)).1 h1).isUnit.ne_zero
    rw [card_eq_of_weierstrass_lem _ h_step_49070, hN, hcard, aux_sym_6778, aux_sym_3242, ite_eq_right (mt hdvd.1 h_step_49070),
      one_mul, show ((p : ℕ) : ℤ) + 1 - ((Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} + 1 : ℕ) : ℤ) =
        p - Nat.card {z : ZMod p × ZMod p //
          (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} by push_cast; ring]
  all_goals
    have h_step_36501 : aux_sym_10141.Δ = 0 := by
      by_contra h
      exact h1 ((hasGoodReduction_iff_isElliptic_reduction (R := R)).2 ⟨isUnit_iff_ne_zero.2 h⟩)
    have h_step_52168 : aux_sym_3242 W p = 0 := by rw [aux_sym_3242, ite_eq_left (hdvd.2 h_step_36501)]
    have h_step_40890 := card_eq_zero_of_weierstrass_lem aux_sym_10141 h_step_36501
    rw [hN, ← Nat.card_eq_fintype_card, hcard] at h_step_40890
    have hm := iff_of_weierstrass_lem_6 R (aux_sym_1217.minimal R) h1
    have hs := iff_of_weierstrass_lem_2 R (aux_sym_1217.minimal R)
    rw [h_step_52168, zero_mul, map_zero, zero_mul, add_zero]
  · obtain ⟨hm', aux_sym_2720⟩ := hs.1 h2
    have hc := hm.1 hm'
    rw [ite_eq_right hc, ite_eq_left aux_sym_2720] at h_step_40890
    rw [show aux_sym_1277 W p = 1 by rw [aux_sym_6778]; linarith, map_one, one_mul]
  · have hc := hm.1 h3
    have aux_sym_2720 : ¬ _ := fun aux_sym_2720 ↦ h2 (hs.2 ⟨h3, aux_sym_2720⟩)
    rw [ite_eq_right hc, ite_eq_right aux_sym_2720] at h_step_40890
    rw [show aux_sym_1277 W p = -1 by rw [aux_sym_6778]; linarith, map_neg, map_one]
    ring
  · have hc : aux_sym_10141.c₄ = 0 := not_not.1 (mt hm.2 h3)
    rw [ite_eq_left hc] at h_step_40890
    rw [show aux_sym_1277 W p = 0 by rw [aux_sym_6778]; linarith, map_zero, zero_mul, sub_zero]

end h_step_41392

section AuxNs5739

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

theorem card_eq_lem_15 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v : ℕ) := by
  have := Fact.mk (primesEquiv v).2
  rw [Nat.card_congr ((ResidueField.mapEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem alg_hom_eq_of_weierstrass_lem_3 (W : WeierstrassCurve ℤ) (K : Type*) [Field K] [Algebra ℚ K] :
    (W.baseChange ℚ).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

end AuxNs5739


end AuxNs3019.AuxNs1978

namespace AuxNs3019

open Polynomial WeierstrassCurve AuxNs1978

open IsDedekindDomain NumberField Rat.HeightOneSpectrum in
theorem aux_lem_31646 : AuxNs1978 := by
  intro W hΔ aux_sym_2099
  have hL : (W.baseChange ℚ).LFunction = ArithmeticFunction.eulerProduct fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ArithmeticFunction.ofPowerSeries (primesEquiv v : ℕ) (PowerSeries.invOfUnit
        ((1 - C (aux_sym_1277 W (primesEquiv v)) * X + C (aux_sym_3242 W (primesEquiv v) *
          (primesEquiv v : ℕ)) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
    rw [LFunction]
    congr 1
    funext v
    have hm := weierstrass_lem_4 W hΔ aux_sym_2099 v
    have : CharZero (v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
    rw [alg_hom_eq_of_weierstrass_lem_3] at hm
    rw [localEulerFactor, localPowerSeries, card_eq_lem_15,
      alg_hom_eq_of_weierstrass_lem_3, alg_hom_of_weierstrass_prime_lem _ W hΔ (primesEquiv v).2
        (card_eq_lem_15 v)]
  rw [weierstrassPrimeDef_23, hL]
  exact aux_lem_27189 (primesEquiv (R := 𝓞 ℚ)) (aux_sym_1277 W) (aux_sym_3242 W)

end AuxNs3019
