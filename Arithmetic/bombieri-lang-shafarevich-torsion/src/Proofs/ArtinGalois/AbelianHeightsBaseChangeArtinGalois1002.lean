module
public import Proofs.ArtinGalois.ArtinGaloisConstantsNsConstantsArtinGaloisEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module Arithmetic2.AbelianHeights.ArtinGaloisConstantsNs

section CoreArithmeticNs3364

private def artinGaloisDef_1002 (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma artin_galois_eq_lem_2510 (r : ℝ) (hr : 0 < r) (x : EReal) :
    artinGaloisDef_1002 r hr x = (r : EReal) * x := rfl

end CoreArithmeticNs3364

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem_12 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma ideal_eq_of_prime_spectrum_lem_26 {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    normalizedLogAbs w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * normalizedLogAbs w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_12 w w' h, map_natCast, Nat.cast_pow]
  have h₁ : placeOrder w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        placeOrder w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, artin_galois_eq_of_prime_spectrum_lem_18, ideal_eq_of_prime_spectrum_lem_36 w w' h]
  have h₂ : placeOrder w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * placeOrder w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, artin_galois_eq_of_prime_spectrum_lem_18, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_12 w w' h, Nat.cast_pow, Real.log_pow]
  simp only [normalizedLogAbs, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (placeOrder w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section SchemesCurvesNs262

private def primeSpectrumDef_14 {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : AbelianHeightsNs168 F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.primeSpectrumDef_46 v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma artin_galois_prop_of_prime_spectrum_inj_lem_2 (m : AbelianHeightsNs168 F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : IsAbovePlace v v') :
    m.PrimeSpectrumInjPrimeSpectrumStruct v ≤ primeSpectrumDef_14 m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma artin_galois_prop_of_prime_spectrum_inj_lem (m : AbelianHeightsNs168 F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → IsAbovePlace v v' →
      x ≤ primeSpectrumDef_14 m v L' K' v') :
    x ≤ m.PrimeSpectrumInjPrimeSpectrumStruct v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end SchemesCurvesNs262

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma ideal_lt_of_prime_spectrum_lem_8 (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma artin_galois_prop_of_prime_spectrum_ideal_lem_4 (φ : E →+* E') (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g)
    (h_step_hyp_46074 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    primeSpectrumDef_14 m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * primeSpectrumDef_14 m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := ideal_lt_of_prime_spectrum_lem_8 (K := K) w'
  rw [← artin_galois_eq_lem_2510 _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_12 w w' hw, map_natCast, Nat.cast_pow]
  have sumDef_264 : m'.primeSpectrumCoeffDef L'' K'' = m.primeSpectrumCoeffDef L'' K'' := by
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, h_step_hyp_46074, hcoeff]
  simp only [primeSpectrumDef_14]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have deriv_coeff_nat_deg_le_lem_6 (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← deriv_coeff_nat_deg_le_lem_6]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [deriv_coeff_nat_deg_le_lem_6]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [AbelianHeightsNs168.primeSpectrumDef_46, sumDef_264, Set.mem_image, Set.mem_ofPred_eq, artin_galois_eq_lem_2510]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs w w'' c, ⟨c, hc, hl, rfl⟩, by rw [ideal_eq_of_prime_spectrum_lem_26 w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [ideal_eq_of_prime_spectrum_lem_26 w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma artin_galois_prop_of_prime_spectrum_ideal_lem_10 {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : IsAbovePlace w' w'') : IsAbovePlace w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma artin_galois_eq_lem_826 (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section IsMatrixLinearLtPred60

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma artin_galois_prop_of_prime_spectrum_lem_28 (m : AbelianHeightsNs168 K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F h_step_hyp_23230 : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field h_step_hyp_23230]
    [Algebra K h_step_hyp_23230] [Algebra F h_step_hyp_23230] [Algebra E h_step_hyp_23230] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F h_step_hyp_23230] [IsScalarTower K E h_step_hyp_23230]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* h_step_hyp_23230)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (h_step_hyp_33898 : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E h_step_hyp_23230 x)
    (h_le_hyp_11166 : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F h_step_hyp_23230 (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (h_step_hyp_30152 : ∀ c : L'', placeOrder w''' (ι c) = e₀ * placeOrder w'' c) :
    primeSpectrumDef_14 m w F h_step_hyp_23230 w''' ≤ primeSpectrumDef_14 m w L'' K'' w'' := by
  have h_ne_zero_hyp_1798 : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have zmodDef_48 (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := h_step_hyp_30152 c
    simp only [placeOrder] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have h_eq_hyp_5634 (x : K) : κ (algebraMap K K'' x) = algebraMap K h_step_hyp_23230 x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', h_le_hyp_11166, hι, ← IsScalarTower.algebraMap_apply]
  have h_eq_hyp_4748 (c : L'') : normalizedLogAbs w w''' (ι c) = normalizedLogAbs w w'' c := by
    simp only [normalizedLogAbs, ← hι, h_step_hyp_30152]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ h_ne_zero_hyp_1798]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' h_step_hyp_23230 := κ.toAlgebra
  let : Algebra L'' h_step_hyp_23230 := ((algebraMap F h_step_hyp_23230).comp ι).toAlgebra
  have : IsScalarTower L'' K'' h_step_hyp_23230 := IsScalarTower.of_algebraMap_eq fun x => (h_le_hyp_11166 x).symm
  have : IsScalarTower L'' F h_step_hyp_23230 := IsScalarTower.of_algebraMap_eq fun x => rfl
  let AbelianHeightsNs490 : Ω[K''⁄L''] →ₗ[K''] Ω[h_step_hyp_23230⁄F] := KaehlerDifferential.map L'' F K'' h_step_hyp_23230
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[h_step_hyp_23230]^g Ω[h_step_hyp_23230⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti h_step_hyp_23230 g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => AbelianHeightsNs490 with
        map_eq_zero_of_eq' := fun v i j core_arithmetic_eq_lem_15176 hij =>
          (exteriorPower.ιMulti h_step_hyp_23230 g).map_eq_zero_of_eq (fun k => AbelianHeightsNs490 (v k)) (congrArg AbelianHeightsNs490 core_arithmetic_eq_lem_15176) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti h_step_hyp_23230 g (fun i => AbelianHeightsNs490 (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have h_eq_hyp_8532 (x : K'') : AbelianHeightsNs490 (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F h_step_hyp_23230 (κ x) :=
    KaehlerDifferential.map_D L'' F K'' h_step_hyp_23230 x
  have supp_deg_mem_lem (a : K'') (y : ⋀[h_step_hyp_23230]^g Ω[h_step_hyp_23230⁄F]) : a • y = κ a • y :=
    (algebraMap_smul h_step_hyp_23230 a y).symm
  have sumDef_264 : Ψ (m.primeSpectrumCoeffDef L'' K'') = m.primeSpectrumCoeffDef F h_step_hyp_23230 := by
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, map_smul, hΨ, h_eq_hyp_8532, h_step_hyp_33898, supp_deg_mem_lem]
  have h_step_hyp_7594 (O : ValuationSubring h_step_hyp_23230) (c : L'')
      (h : InLogLattice (O.comap κ) (algebraMap L'' K'' c) (m.primeSpectrumCoeffDef L'' K'')) :
      InLogLattice O (algebraMap F h_step_hyp_23230 (ι c)) (m.primeSpectrumCoeffDef F h_step_hyp_23230) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← sumDef_264, hω, map_smul, supp_deg_mem_lem, h_le_hyp_11166, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, supp_deg_mem_lem, hΨ]
    congr 2
    funext i
    rw [map_smul, h_eq_hyp_8532, ← algebraMap_smul h_step_hyp_23230, map_inv₀]
    rfl
  simp only [primeSpectrumDef_14]
  refine iSup_le fun O => iSup_le fun h_step_hyp_29690 => iSup_le fun h_step_hyp_32062 => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, h_le_hyp_11166, h_step_hyp_29690, zmodDef_48]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := h_step_hyp_32062 (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, h_eq_hyp_5634]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨normalizedLogAbs w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, h_step_hyp_7594 O c hl, rfl⟩,
    by rw [h_eq_hyp_4748]⟩


private lemma artin_galois_prop_of_prime_spectrum_ideal_lem_12 (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (h_step_hyp_23230 : Type) (_ : Field h_step_hyp_23230)
      (_ : Algebra L h_step_hyp_23230) (_ : Algebra F h_step_hyp_23230) (_ : Algebra E' h_step_hyp_23230) (_ : IsScalarTower L F h_step_hyp_23230)
      (_ : IsScalarTower L E' h_step_hyp_23230) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* h_step_hyp_23230)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' h_step_hyp_23230)
        (IsScalarTower.toAlgHom L F h_step_hyp_23230)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' h_step_hyp_23230)) = ⊤ ∧ IsAbovePlace w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' h_step_hyp_23230 (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F h_step_hyp_23230 (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', placeOrder w''' (ι c) = e₀ * placeOrder w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, h_step_hyp_30152⟩ := PrimeSpectrumValPrimeSpectrumStruct w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨h_step_hyp_23230, _, _, _, _, _, _, κ, hi, ha, h_step_hyp_33898, h_le_hyp_11166⟩ := artin_galois_prop_lem_2378 φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, h_step_hyp_23230, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_step_hyp_33898, h_le_hyp_11166, he₀, h_step_hyp_30152⟩

private lemma artin_galois_prop_of_prime_spectrum_ideal_lem_6 (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g)
    (h_step_hyp_46074 : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (h_step_hyp_23230 : Type) (_ : Field h_step_hyp_23230)
      (_ : Algebra L h_step_hyp_23230) (_ : Algebra F h_step_hyp_23230) (_ : Algebra E' h_step_hyp_23230) (_ : IsScalarTower L F h_step_hyp_23230)
      (_ : IsScalarTower L E' h_step_hyp_23230) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' h_step_hyp_23230)
        (IsScalarTower.toAlgHom L F h_step_hyp_23230)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' h_step_hyp_23230)) = ⊤ ∧ IsAbovePlace w' w''' ∧
      primeSpectrumDef_14 m' w' F h_step_hyp_23230 w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * primeSpectrumDef_14 m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, h_step_hyp_23230, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_step_hyp_33898, h_le_hyp_11166, he₀, h_step_hyp_30152⟩ :=
    artin_galois_prop_of_prime_spectrum_ideal_lem_12 φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, h_step_hyp_23230, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K h_step_hyp_23230 := ((algebraMap L h_step_hyp_23230).comp (algebraMap K L)).toAlgebra
  let : Algebra E h_step_hyp_23230 := ((algebraMap E' h_step_hyp_23230).comp φ).toAlgebra
  have : IsScalarTower K F h_step_hyp_23230 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L h_step_hyp_23230 (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F h_step_hyp_23230]
    rfl
  have : IsScalarTower K E h_step_hyp_23230 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L h_step_hyp_23230 (algebraMap K L x) = algebraMap E' h_step_hyp_23230 (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' h_step_hyp_23230, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := ideal_lt_of_prime_spectrum_lem_8 (K := K) w'
  rw [artin_galois_prop_of_prime_spectrum_ideal_lem_4 φ m m' h_step_hyp_46074 hcoeff w w' hw w''']
  exact (artinGaloisDef_1002 _ hr).monotone (artin_galois_prop_of_prime_spectrum_lem_28 m w w'' w''' ι κ hι h_step_hyp_33898 h_le_hyp_11166 e₀ he₀ h_step_hyp_30152)

end IsMatrixLinearLtPred60

theorem coeff_eq_lem_376 : IsArtinGaloisMemPred20 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ h_step_hyp_46074 hcoeff w w' hw
  have hr := ideal_lt_of_prime_spectrum_lem_8 (K := K) w'
  rw [← artin_galois_eq_lem_2510 _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine artin_galois_prop_of_prime_spectrum_inj_lem m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, h_step_hyp_23230, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      artin_galois_prop_of_prime_spectrum_ideal_lem_6 φ hφ hK m m' h_step_hyp_46074 hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, artin_galois_eq_lem_2510]
    exact (artin_galois_prop_of_prime_spectrum_inj_lem_2 m' w' w''' hi ha hab).trans hle
  · refine artin_galois_prop_of_prime_spectrum_inj_lem m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      inj_prop_lem_238 (artin_galois_prop_lem_506 hK) (AlgHom.toRingHom _)
    rw [artin_galois_prop_of_prime_spectrum_ideal_lem_4 φ m m' h_step_hyp_46074 hcoeff w w' hw w'', ← artin_galois_eq_lem_2510 _ hr]
    exact (artinGaloisDef_1002 _ hr).monotone (artin_galois_prop_of_prime_spectrum_inj_lem_2 m w w'' hinj
      (artin_galois_eq_lem_826 φ hφ h₂) (artin_galois_prop_of_prime_spectrum_ideal_lem_10 w w' hw w'' h₃))

end Arithmetic2.AbelianHeights
