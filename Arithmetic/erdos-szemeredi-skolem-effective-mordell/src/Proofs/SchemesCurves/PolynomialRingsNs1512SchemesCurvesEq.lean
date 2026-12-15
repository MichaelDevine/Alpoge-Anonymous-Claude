module
public import Proofs.PolynomialRings.PolynomialRingsNs2034PolynomialRingsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype PolynomialRingsNs2034

public theorem schemes_curves_eq_lem_474 : PolynomialRingsNs2034 := by
  intro hIJ matrix_eq_zero_lem_168 hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, h_step_hyp_49156, zmodDef_48, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  have h_step_hyp_23690 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_coeff_hyp_20 : (map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    coeff_ne_zero_of_mvpoly_poly_lem_16 p π.size.2.2.1 hp π.ne_zero.2.2.1
  have h_step_hyp_5048 : map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) π.Δ ≠ 0 := fun h => h_coeff_hyp_20 (by rw [h]; simp)
  have h_le_hyp_11266 : aeval t π.Δ ≠ 0 := by
    rw [← h_step_hyp_23690]
    exact (map_ne_zero_iff _ hinj).2 h_step_hyp_5048
  have h_eq_hyp_4462 := π.homogeneous.1.map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))
  have IsPolyCoeffNatDegLePred6 := h_eq_hyp_4462.totalDegree h_step_hyp_5048
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [IsPolyCoeffNatDegLePred6]; exact h_eq_hyp_4462) (by rw [IsPolyCoeffNatDegLePred6]; exact h_coeff_hyp_20) hg hfp h_step_hyp_49156
  have h_step_hyp_28096 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← h_step_hyp_23690]; exact (zmodDef_48 _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let MatrixLinearNs776 : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : MatrixLinearNs776.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact h_le_hyp_11266.isUnit⟩
  let ev : MatrixLinearNs776.Ring →+* S := (MatrixLinearNs776.lift y mvpoly_poly_coeff_eq_lem_106).toRingHom
  have h_step_hyp_19518 : ∀ g, ev (algebraMap _ MatrixLinearNs776.Ring g) = aeval t g := fun g => (MatrixLinearNs776.lift y mvpoly_poly_coeff_eq_lem_106).commutes g
  have h_step_hyp_6926 : ev MatrixLinearNs776.X = y := MatrixLinearNs776.lift_X y mvpoly_poly_coeff_eq_lem_106
  set coreArithmeticDef_228 : Fin (n + 2) → MatrixLinearNs776.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) MatrixLinearNs776.Ring (X j) with h_step_hyp_7378
  have h_step_hyp_41206 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval coreArithmeticDef_228 g = algebraMap _ MatrixLinearNs776.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, coreArithmeticDef_228]
  have h_eq_hyp_4236 : (aeval coreArithmeticDef_228).toRingHom = algebraMap _ MatrixLinearNs776.Ring := RingHom.ext h_step_hyp_41206
  have h_le_hyp_12488 : IsUnit (aeval coreArithmeticDef_228 π.Δ) := by
    rw [h_step_hyp_41206]
    have h2 : IsUnit (Polynomial.aeval MatrixLinearNs776.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval coreArithmeticDef_228).toRingHom MatrixLinearNs776.X = 0 := by
    rw [h_eq_hyp_4236, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := MatrixLinearNs776)).1
  obtain ⟨i₀, j₀, matrix_linear_exists_lem_288⟩ := π.point
  have hP := matrix_linear_exists_lem_288 MatrixLinearNs776.Ring coreArithmeticDef_228 MatrixLinearNs776.X h_le_hyp_12488.unit h_le_hyp_12488.unit_spec.symm hFH
  set xH : Option ι → MatrixLinearNs776.Ring := fun o => h_le_hyp_12488.unit⁻¹.1 * (π.num o).eval₂ (aeval coreArithmeticDef_228).toRingHom MatrixLinearNs776.X with hxH
  set matrixLinearDef_154 : Fin π.N → MatrixLinearNs776.Ring := fun k => h_le_hyp_12488.unit⁻¹.1 * (π.complex_analytic_eq_lem_98 k).eval₂ (aeval coreArithmeticDef_228).toRingHom MatrixLinearNs776.X with h_mem_hyp_3410
  have h_step_hyp_43590 : Specialises w (xH ∘ some) := hP.1
  have h_step_hyp_11214 : ∀ j, coreArithmeticDef_228 j = ∑ q, (π.ℓ j q : MatrixLinearNs776.Ring) * schemesCurvesDef_318 ρ θ u xH q := hP.2.2.1
  have h_step_hyp_35582 : matrixLinearDef_154 ∘ π.base = coreArithmeticDef_228 := hP.2.2.2.1
  have h_step_hyp_62354 : ∀ q, matrixLinearDef_154 (π.product q) = π.lead * schemesCurvesDef_318 ρ θ u xH q := hP.2.2.2.2.1
  have h_step_hyp_12328 : ∀ i, aeval matrixLinearDef_154 (π.rel i) = 0 := hP.2.2.2.2.2.1
  have h_step_hyp_60776 : ∀ k, (π.eqn k).eval₂ (aeval coreArithmeticDef_228).toRingHom (matrixLinearDef_154 k) = 0 := hP.2.2.2.2.2.2
  have h_step_hyp_39378 : ev.comp (aeval coreArithmeticDef_228).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [h_eq_hyp_4236]; exact RingHom.ext h_step_hyp_19518
  have h_step_hyp_39976 : ev (h_le_hyp_12488.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun h_step_hyp_39378 π.Δ)
  have h_step_hyp_41846 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval coreArithmeticDef_228).toRingHom MatrixLinearNs776.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, h_step_hyp_39378, h_step_hyp_6926]
  have hL : ∀ o, ev (xH o) = IsCardAbsSumLePred2 π t y o := fun o => by
    simp only [xH, IsCardAbsSumLePred2, map_mul, h_step_hyp_39976, h_step_hyp_41846]
  have h_step_hyp_2096 : ∀ j, ev (coreArithmeticDef_228 j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) MatrixLinearNs776.Ring (X j)) = t j
    rw [h_step_hyp_19518, aeval_X]
  have h_step_hyp_21796 : ∀ j, ev (matrixLinearDef_154 (π.base j)) = t j := fun j => by
    rw [show matrixLinearDef_154 (π.base j) = coreArithmeticDef_228 j from congrFun h_step_hyp_35582 j, h_step_hyp_2096]
  have h_step_hyp_20756 : Specialises w (IsCardAbsSumLePred2 π t y ∘ some) := fun g hg => by
    have := congrArg ev (h_step_hyp_43590 g hg)
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (matrixLinearDef_154 k) ∈ O := fun k => by
    refine polynomial_rings_mem_of_poly_coeff_lem_2 O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (matrixLinearDef_154 k)) ?_
    · rw [Polynomial.coeff_map]; exact h_step_hyp_28096 _
    · rw [Polynomial.eval_map, ← h_step_hyp_39378, ← Polynomial.hom_eval₂, h_step_hyp_60776, map_zero]
  set matrix_linear_mem_lem_1936 : Fin π.N → O := fun k => ⟨ev (matrixLinearDef_154 k), hint k⟩ with h_step_hyp_4262
  have h_mem_hyp_2126 : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval matrix_linear_mem_lem_1936 g : O) : S) = ev (aeval matrixLinearDef_154 g) := fun g => by
    show algebraMap O S _ = _
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    rfl
  have h_step_hyp_8046 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => matrix_linear_mem_lem_1936 (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
    exact congrArg (fun x => aeval x g) (funext h_step_hyp_21796)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (matrix_linear_mem_lem_1936 k))
    (fun i => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_mem_hyp_2126, h_step_hyp_12328, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (matrix_linear_mem_lem_1936 k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (matrix_linear_mem_lem_1936 (π.base j))) from rfl, ← polynomial_rings_eq_of_mvpoly_poly_lem_142,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_step_hyp_8046, ← h_step_hyp_23690]
      exact ((zmodDef_48 _).2).2 h_step_hyp_49156)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (matrix_linear_mem_lem_1936 k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (matrix_linear_mem_lem_1936 (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← polynomial_rings_eq_of_mvpoly_poly_lem_142,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_step_hyp_8046, ← h_step_hyp_23690, map_rename] at h0
      exact hres _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_4 p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((zmodDef_48 _).2).1 h0))
  have h_step_hyp_22058 : IsMvpolyPolyPropPred44 (card (Fin (n + 2))) π.rel (ev ∘ matrixLinearDef_154) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact val_eq_of_mvpoly_poly_lem_6 O (n + 2) π.rel matrix_linear_mem_lem_1936 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_39224 : ∀ ξ : Fin (n + 2) → S, ∃ δ, MatrixLinearNs24.CoreArithmeticNs1076 p ev 1 δ ∧ ∀ j, δ (matrixLinearDef_154 (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, h_step_hyp_12968⟩ := matrix_eq_zero_lem_168 p (Fin (n + 2)) S MatrixLinearNs776 ev ξ
    exact ⟨δ, hδ, fun j => by rw [show matrixLinearDef_154 (π.base j) = coreArithmeticDef_228 j from congrFun h_step_hyp_35582 j]; exact h_step_hyp_12968 j⟩
  obtain ⟨h_eq_hyp_5978, h_det_le_hyp_2, h_ne_zero_hyp_66⟩ := hIJ p MatrixLinearNs776.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev matrixLinearDef_154 π.base π.rel h_step_hyp_12328 hint h_step_hyp_22058 h_step_hyp_39224
  set δ : MvPolynomial ι ℤ → S := fun g => h_eq_hyp_5978 (aeval (xH ∘ some) g) with h_step_hyp_59250
  have h_step_hyp_27818 : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (IsCardAbsSumLePred2 π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (IsCardAbsSumLePred2 π t y ∘ some) g
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
      simp [Function.comp_def, hL]
  have h_step_hyp_50226 : IsMvpolyPolyPropPred126 p (ArtinGaloisNs1256.primePrimeDef w) (IsCardAbsSumLePred2 π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := h_det_le_hyp_2.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [h_step_hyp_27818] at this
    · have hG' : aeval w G = 0 := by simpa [ArtinGaloisNs1256.primePrimeDef] using hG
      show h_eq_hyp_5978 (aeval (xH ∘ some) G) = 0
      rw [h_step_hyp_43590 G hG', h_det_le_hyp_2.core_arithmetic_eq_zero_lem_6]
  set coreArithmeticDef_2286 : β × α × α → S := schemesCurvesDef_318 ρ θ u (IsCardAbsSumLePred2 π t y) with h_step_hyp_56522
  have h_step_hyp_60356 : ∀ q, ev (schemesCurvesDef_318 ρ θ u xH q) = coreArithmeticDef_2286 q := fun q => by
    simp only [schemesCurvesDef_318, coreArithmeticDef_2286, map_mul, map_pow, hL]
  have h_ne_zero_hyp_1492 : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have h_eq_hyp_2826 : ∀ q, coreArithmeticDef_2286 q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [h_step_hyp_62354, map_mul, map_natCast, h_step_hyp_60356] at h
    rw [← inv_mul_cancel_left₀ h_ne_zero_hyp_1492 (coreArithmeticDef_2286 q)]
    exact mul_mem (polynomial_rings_mem_of_prime_lem_20 p O _) h
  have h_step_hyp_38904 : ∀ q, h_eq_hyp_5978 (schemesCurvesDef_318 ρ θ u xH q) ∈ O := fun q => by
    refine polynomial_rings_mem_of_prime_lem_12 p O h_det_le_hyp_2 π.lead _ h_ne_zero_hyp_1492 (by rw [h_step_hyp_60356]; exact h_eq_hyp_2826 q) ?_
    rw [← h_step_hyp_62354]
    exact h_ne_zero_hyp_66 _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * coreArithmeticDef_2286 q := fun j => by
    rw [← h_step_hyp_2096, h_step_hyp_11214 j, map_sum]
    simp only [map_mul, map_intCast, h_step_hyp_60356]
  have core_arithmetic_eq_lem_1284 : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((zmodDef_48 _).2).1 h
  obtain ⟨qs, hqs⟩ := val_exists_of_sum_lem_2 O coreArithmeticDef_2286 (π.ℓ 1) h_eq_hyp_2826 (by rw [← htS]; exact core_arithmetic_eq_lem_1284)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : IsCardAbsSumLePred2 π t y (some (θ a₀)) = 1 := by
    have h := h_step_hyp_20756 (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (IsCardAbsSumLePred2 π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (IsCardAbsSumLePred2 π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (coreArithmeticDef_2286 (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_eq_hyp_2826 _)) ?_
    rw [← hqs]
    simp only [coreArithmeticDef_2286, schemesCurvesDef_318, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have h_step_hyp_47066 : IsCardAbsSumLePred2 π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have h_step_hyp_36090 : IsMatrixLinearNeZeroPred56 p O (IsCardAbsSumLePred2 π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨h_step_hyp_47066, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set coreArithmeticDef_2596 := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with h_log_height_le_hyp_20
      have h_step_hyp_21568 : ∀ b'', schemesCurvesDef_318 ρ θ u xH (qs.1, a', b'') = coreArithmeticDef_2596 * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev coreArithmeticDef_2596 ^ p * h_eq_hyp_5978 (xH (some (θ b''))) + IsCardAbsSumLePred2 π t y (some (θ b'')) ^ p * h_eq_hyp_5978 coreArithmeticDef_2596 ∈ O :=
        fun b'' => by
          rw [← hL, ← h_det_le_hyp_2.map_mul, ← h_step_hyp_21568]
          exact h_step_hyp_38904 _
      have h_step_hyp_14574 : ∀ b'', ev coreArithmeticDef_2596 * IsCardAbsSumLePred2 π t y (some (θ b'')) = coreArithmeticDef_2286 (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← h_step_hyp_21568, h_step_hyp_60356]
      exact polynomial_rings_mem_of_val_lem_8 O p (by rw [h_step_hyp_14574]; exact hM) (hE a') (hE b') (by rw [h_step_hyp_14574]; exact h_eq_hyp_2826 _)
  obtain ⟨i', hi'⟩ := hc S O (IsCardAbsSumLePred2 π t y ∘ some) δ a' h_step_hyp_20756 h_step_hyp_50226 h_step_hyp_36090 j
  exact polynomial_rings_mem_of_val_lem_26 O p ρ b hi' (ha' a) h1 (h_eq_hyp_2826 (i', a', a')) (h_eq_hyp_2826 (i, a', a'))

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1512
