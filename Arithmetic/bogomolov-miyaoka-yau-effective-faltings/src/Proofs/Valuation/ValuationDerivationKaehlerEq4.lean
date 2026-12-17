import Proofs.IntermediateField.IntermediateFieldMvpolyPoly98
import Proofs.Derivation.DerivationKaehlerPolyMem
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler3

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5216

namespace aux_sym_5167.AuxNs5921.AuxNs5975

theorem prod_eq_of_kaehler_lem (f w g : RatFunc ℚ) (hw : w ≠ 0) (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X) :
    aux_decl_196 ℚ 2 aux_sym_363 f = (f * w ^ 2 / g ^ 2 / ∏ _e : Fin 2, ∏ _i : Fin 1, w) •
      (PiTensorProduct.tprod (RatFunc ℚ) fun _ : Fin 2 => wedgeD_2 ℚ 1 fun _ : Fin 1 => w :
        PluriFormInternal ℚ (RatFunc ℚ) 1 2) := by
  have h1 : wedgeD_2 ℚ 1 (fun _ : Fin 1 => w) = g • wedgeD_2 ℚ 1 aux_sym_363 := by
    have := (exteriorPower.ιMulti (RatFunc ℚ) 1 (M := Ω[RatFunc ℚ⁄ℚ])).map_smul_univ (fun _ => g)
      (fun _ => KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    simpa [wedgeD_2, aux_sym_363, hD] using this
  have h2 := (PiTensorProduct.tprod (RatFunc ℚ) (s := fun _ : Fin 2 => ⋀[RatFunc ℚ]^1 (Ω[RatFunc ℚ⁄ℚ]))).map_smul_univ
    (fun _ => g) (fun _ => wedgeD_2 ℚ 1 aux_sym_363)
  rw [h1, aux_decl_196, h2, smul_smul]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem aux_eq_lem_15137 {L : Type} [Field L] (O : ValuationSubring L) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    (hab : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 ha) ?_
  calc 1 = O.valuation a * O.valuation b := by rw [← map_mul, hab, map_one]
    _ ≤ O.valuation a * 1 := by gcongr; exact (O.valuation_le_one_iff _).2 hb
    _ = O.valuation a := mul_one _

theorem aux_lem_1927 (O : ValuationSubring (RatFunc ℚ)) (hX : RatFunc.X ∈ O) :
    auxDef_13688.aux_decl_540 O (0 : Fin 1) auxDef_5222 := by
  refine ⟨0, (0 : Fin 1), fun i => ?_, ?_, fun _ => le_rfl⟩
  · fin_cases i
    · simp [aux_sym_215]
    · simpa [aux_sym_215] using hX
  · show O.valuation auxDef_5222 = O.valuation (aeval aux_sym_215.x mvpolyDef_13 / aux_sym_215.x 0 ^ 6)
    rw [aeval_eq_lem_86, aux_sym_215.x_zero, one_pow, div_one]

theorem of_kaehler_option_lem (O : ValuationSubring (RatFunc ℚ)) (f w g : RatFunc ℚ) (l : Option (Fin 1)) (hw : w ≠ 0)
    (hg : g ≠ 0)
    (hD : KaehlerDifferential.D ℚ (RatFunc ℚ) w = g • KaehlerDifferential.D ℚ (RatFunc ℚ) RatFunc.X)
    (hl : l.elim (O.valuation w = 1) fun j => auxDef_13688.aux_decl_540 O j w)
    (aux_sym_6589 : O.valuation (f * w ^ 2 / g ^ 2) ^ 2 ≤ ∏ _e : Fin 2, ∏ _i : Fin 1, O.valuation w ^ l.elim 0 auxDef_13688.weight) :
    auxDef_13688.AuxNs19 O (aux_decl_196 ℚ 2 aux_sym_363 f) := by
  refine ⟨1, fun _ => f * w ^ 2 / g ^ 2, fun _ _ _ => w, fun _ _ _ => l, fun _ _ _ => ?_, fun _ => aux_sym_6589, ?_⟩
  · cases l with
    | none => exact hl
    | some j => exact Or.inl hl
  · rw [Fin.sum_univ_one]
    exact prod_eq_of_kaehler_lem f w g hw hg hD

theorem aux_lem_561 (i : Fin 2) (O : ValuationSubring (RatFunc ℚ))
    (hO : ∀ a : ℚ, algebraMap ℚ (RatFunc ℚ) a ∈ O) :
    auxDef_13688.AuxNs19 O (aux_decl_196 ℚ 2 aux_sym_363 (coeff i)) := by
  have hi : (i : ℕ) ≤ 1 := Nat.lt_succ_iff.1 i.2
  have hs : O.valuation auxDef_5222 ≠ 0 := (Valuation.ne_zero_iff _).2 aux_ne_zero_lem_1172
  by_cases hX : RatFunc.X ∈ O
  · by_cases hX1 : O.valuation RatFunc.X = 1
    · have aux_sym_10106 : O.valuation (6 : RatFunc ℚ) = 1 := by
        refine aux_eq_lem_15137 O (b := algebraMap ℚ (RatFunc ℚ) 6⁻¹) ?_ (hO _) ?_
        · simp
        · simp
      refine of_kaehler_option_lem O _ auxDef_5222 (6 * RatFunc.X ^ 5) (some 0) aux_ne_zero_lem_1172
        (mul_ne_zero (by norm_num) (pow_ne_zero _ RatFunc.X_ne_zero)) ?_ (aux_lem_1927 O hX) ?_
      · rw [auxDef_5222, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, ← smul_assoc,
          nsmul_eq_mul]
        norm_num
      · simp [coeff, auxDef_13688, map_mul, map_div₀, map_pow, hX1, aux_sym_10106]
        rw [sq (O.valuation auxDef_5222), ← mul_assoc, inv_mul_cancel₀ hs, one_mul, sq]
    · have hlt : O.valuation RatFunc.X < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hX) hX1
      have hw := Valuation.map_one_add_of_lt _ hlt
      refine of_kaehler_option_lem O _ (1 + RatFunc.X) 1 none ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero))
        one_ne_zero (by simp) hw ?_
      have aux_sym_10106 : O.valuation (RatFunc.X ^ 6) < O.valuation 1 := by
        rw [map_pow, map_one]
        exact pow_lt_one₀ zero_le hlt (by norm_num)
      have hs1 : O.valuation auxDef_5222 = 1 := by
        rw [auxDef_5222, Valuation.map_sub_eq_of_lt_right _ aux_sym_10106, map_one]
      simp [coeff, map_mul, map_div₀, map_pow, hw, hs1]
      exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hlt.le)
  · have hgt : 1 < O.valuation RatFunc.X := lt_of_not_ge fun h => hX ((O.valuation_le_one_iff _).1 h)
    have hinv : O.valuation RatFunc.X⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hgt)).2 hgt
    have hw := Valuation.map_one_add_of_lt _ hinv
    refine of_kaehler_option_lem O _ (1 + RatFunc.X⁻¹) (-RatFunc.X⁻¹ ^ 2) none
      ((Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)) (by simp [RatFunc.X_ne_zero])
      (by simp [Derivation.leibniz_inv]) hw ?_
    have aux_sym_10106 : O.valuation 1 < O.valuation (RatFunc.X ^ 6) := by
      rw [map_pow, map_one]
      exact one_lt_pow₀ hgt (by norm_num)
    have h_step_52984 : O.valuation auxDef_5222 = O.valuation RatFunc.X ^ 6 := by
      rw [auxDef_5222, Valuation.map_sub_eq_of_lt_left _ aux_sym_10106, map_pow]
    simp [coeff, map_mul, map_div₀, map_pow, hw, h_step_52984]
    refine pow_le_one₀ zero_le ?_
    rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_one₀ (pow_pos (zero_lt_one.trans hgt) _)]
    exact pow_le_pow_right₀ hgt.le (by omega)

theorem coeff_lem_38 : auxDef_13688.algHomDef_213 2 aux_sym_363 coeff := by
  have hind : AlgebraicIndependent ℚ aux_sym_363 :=
    algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
  obtain ⟨D, hD⟩ := AuxNs2191.derivation_eq_lem_12 aux_sym_363 hind
  refine ⟨one_pos, ⟨fun h => ?_, aux_sym_363, hind, fun i => ?_⟩, fun i O hO => aux_lem_561 i O hO⟩
  · have := congrArg (DerivationKaehlerNs.linearMapDef_3 2 D) h
    simp [aux_decl_196, DerivationKaehlerNs.prod_eq_of_derivation_lem_11, DerivationKaehlerNs.matrix_det_eq_of_derivation_lem_12, hD, coeff, aux_ne_zero_lem_1172] at this
  · fin_cases i
    simp [aux_decl_196, coeff, aux_sym_363, smul_smul, div_eq_mul_inv]

end aux_sym_5167.AuxNs5921.AuxNs5975
