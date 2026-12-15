import Proofs.ArtinGalois.ArtinGaloisNs2752ArtinGalois608
import Proofs.MatrixLinear.MatrixLinearNs198DerivMemSubmodule
import Proofs.PolynomialRings.CoreArithmeticNs1218ArtinGalois1026

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.WittSubspaceNs904

namespace Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752

theorem prod_eq_lem_496 (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    power_2 ℚ 2 ArtinGaloisStruct12 f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => wedgeD ℚ 1 fun _ : Fin 1 => w :
        PluriForm ℚ (RatFunc ℚ) 1 2) := by
  have h1 : wedgeD ℚ 1 (fun _ : Fin 1 => w) = g • wedgeD ℚ 1 ArtinGaloisStruct12 := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [wedgeD, ArtinGaloisStruct12, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => wedgeD ℚ 1 ArtinGaloisStruct12)
  rw [h1, power_2, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem val_eq_lem_416 {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem schemes_curves_prop_lem_88 (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    artinGaloisDef_1570.MvpolyPolyStruct58 O (0 : Fin 1) artinGaloisDef_608 := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [poly_eq_lem_2]
    · simpa [poly_eq_lem_2] using hX
  · show O.valuation artinGaloisDef_608 = O.valuation (aeval poly_eq_lem_2.x mvpolyPolyDef_68 / poly_eq_lem_2.x 0 ^ 6)
    rw [artin_galois_eq_lem_5354, poly_eq_lem_2.x_zero, one_pow, div_one]

theorem schemes_curves_prop_of_val_prod_lem (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => artinGaloisDef_1570.MvpolyPolyStruct58 O j w)
    (core_arithmetic_eq_lem_15176 : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 artinGaloisDef_1570.weight) :
    artinGaloisDef_1570.LinearRecurrenceNs O (power_2 ℚ 2 ArtinGaloisStruct12 f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => core_arithmetic_eq_lem_15176, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact prod_eq_lem_496 f w g hw hg hD

theorem core_arithmetic_prop_lem_50 (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    artinGaloisDef_1570.LinearRecurrenceNs O (power_2 ℚ 2 ArtinGaloisStruct12 (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation artinGaloisDef_608 ≠ 0 := (Valuation.ne_zero_iff _).2 artin_galois_ne_zero_lem_874
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have core_arithmetic_eq_lem_23628 : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine val_eq_lem_416 O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine schemes_curves_prop_of_val_prod_lem O _ artinGaloisDef_608 (6 * RatFunc.X ^ 5) (some 0) artin_galois_ne_zero_lem_874
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (schemes_curves_prop_lem_88 O hX) ?_
      · rw [artinGaloisDef_608, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, artinGaloisDef_1570, map_mul, map_div₀, map_pow, hX1, core_arithmetic_eq_lem_23628]
        rw [sq (O.valuation artinGaloisDef_608), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine schemes_curves_prop_of_val_prod_lem O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have core_arithmetic_eq_lem_23628 : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation artinGaloisDef_608 = 1 := by
        rw [artinGaloisDef_608, Valuation.map_sub_eq_of_lt_right _ core_arithmetic_eq_lem_23628, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine schemes_curves_prop_of_val_prod_lem O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have core_arithmetic_eq_lem_23628 : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have h_lt_hyp_2168 : O.valuation artinGaloisDef_608 = O.valuation RatFunc.X ^ 6 := by
      rw [artinGaloisDef_608, Valuation.map_sub_eq_of_lt_left _ core_arithmetic_eq_lem_23628, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, h_lt_hyp_2168]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem coeff_eq_lem_504 : artinGaloisDef_1570.IsFinPlaceEqZeroPred 2 ArtinGaloisStruct12 coeff := by
  have hind : AlgebraicIndependent ℚ ArtinGaloisStruct12 :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := CoreArithmeticNs1218.schemes_curves_eq_lem_788 ArtinGaloisStruct12 hind
  refine ⟨one_pos, ⟨fun h => ?_, ArtinGaloisStruct12, hind, fun i => ?_⟩, fun i O hO => core_arithmetic_prop_lem_50 i O hO⟩
  · have := congrArg (MatrixLinearNs198.matrixLinearDef_50 2 D) h
    simp [power_2, MatrixLinearNs198.prod_eq_lem_502, MatrixLinearNs198.matrix_det_eq_lem_164, hD, coeff, artin_galois_ne_zero_lem_874] at this
  · fin_cases i
    simp [power_2, coeff, ArtinGaloisStruct12, smul_smul, div_eq_mul_inv]

end Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752
