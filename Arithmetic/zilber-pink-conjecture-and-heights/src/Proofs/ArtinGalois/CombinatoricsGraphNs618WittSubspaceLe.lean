module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart49
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLePred22
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs1466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem witt_subspace_le_lem_1076 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem artin_galois_eq_lem_10324 (Q e : ℕ) :
    toF (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) e) = ConvexMeasureNs2026.matrixDef_770 ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, ConvexMeasureNs2026.matrixDef_770]

omit [IsGalois ℚ L] in
theorem artin_galois_le_lem_3416 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have h_eq_hyp_9128 : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [ConvexMeasureNs2026.matrixDef_770, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, h_eq_hyp_9128]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem artin_galois_eq_lem_6662 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {p : L × L} (hp : E.MatrixLinearNs2764 p) (j : ℕ) :
    (E.convex_measure_eq_lem_120 p).step ((E.PolynomialRingsNs1248 : ℝ) - j) = (E.polynomialRingsDef_1168 (j + 1)).map (ConvexMeasureNs2026.matrixDef_770 p (j + 1)) := by
  rw [E.toData2.matrix_linear_eq_lem_7882 hp, ConvexMeasureNs2022.convex_measure_eq_lem_6566 h E (j := j) (a := (E.PolynomialRingsNs1248 : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem artin_galois_eq_lem_1562 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {p : L × L} (hp : E.MatrixLinearNs2764 p) (j : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 p).step ((E.PolynomialRingsNs1248 : ℝ) - j)) = E.rho (j + 1) := by
  rw [artin_galois_eq_lem_6662 h E hp j, ← E.toData2.matrix_le_lem_62 (j + 1) hp, (E.toData2.matrixLinearDef_1052 (j + 1)).convex_measure_ne_zero_lem_90 hp.1,
    E.toData2.matrix_linear_eq_lem_7864]

theorem artin_galois_eq_lem_6542 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (j : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) + E.rho (j + 1) := by
  simp [ConvexMeasureNs2026.Data2.rho]

theorem artin_galois_le_lem_2312 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) :
    e * E.rho e - (E.toData2.matrixLinearDef_1052 e).matrix_linear_le_lem_12 ≤ ConvexMeasureNs826.matrixLinearDef_900 (E.toData2.matrix_linear_le_lem_2438 e e) := by
  have hm := (E.toData2.matrixLinearDef_1052 e).convex_measure_eq_of_mono_lem_38
  have ht := (E.toData2.matrix_linear_le_lem_1820 e).tendsto_prop_of_matrix_lem
  have := hm.ge_of_tendsto ht e
  rw [E.toData2.matrix_linear_eq_lem_7864] at this
  have hb : (E.toData2.matrixLinearDef_1052 e).b e = E.toData2.matrix_linear_le_lem_2438 e e := rfl
  rw [hb] at this
  linarith

theorem artin_galois_le_lem_3124 (S : h.W.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 S ≤ 1 := by
  calc _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
    _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, h.W.mass]; simp

theorem log_card_le_lem_122 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.PolynomialRingsNs1248 →
    h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1)) - h.sumDef_304 (E.polynomialRingsDef_1168 j) - Real.log Q * (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 -
        c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤
      h.sumDef_304 ((E.convex_measure_eq_lem_120 ((Q : L), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)) := by
  obtain ⟨cont_deriv_norm_eq_lem_4, h_card_le_hyp_84, log_height_le_lem_26⟩ := ArtinGaloisNs558.log_card_le_lem_136 h
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hnorm⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  have h_step_hyp_27606 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  refine ⟨Real.log artinGaloisDef_1328 + 8 + 4 * cont_deriv_norm_eq_lem_4, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.MatrixLinearNs2764 ((Q : L), 1) := ConvexMeasureNs2022.convex_measure_prop_lem_1668 h E hg hQ
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_le_hyp_1950 : 0 < artinGaloisDef_1328 * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos h_lt_hyp_742 j)
  have hN : IsAbsMatrixLePred (matrixDef_8 h.b (toF (ConvexMeasureNs2026.matrixDef_770 ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (artinGaloisDef_1328 * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => artin_galois_le_lem_3416 hQ j u i)
  have hvol := h.toExt.log_card_le_of_matrix_lem (E.polynomialRingsDef_1168 (j + 1)) (witt_subspace_le_lem_1076 h E (j + 1)) _ h_le_hyp_1950 hN
  rw [artin_galois_eq_lem_10324, ArtinGaloisNs260.artin_galois_eq_lem_5286 h E hp j, ← artin_galois_eq_lem_6662 h E hp j] at hvol
  have det_exists_lem_30 := log_height_le_lem_26 (E.polynomialRingsDef_1168 j) (witt_subspace_le_lem_1076 h E j) hQ
  have h_eq_hyp_2368 := ArtinGaloisNs324.log_card_le_lem_234 h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := artin_galois_eq_lem_1562 h E hp j
  have h3 := artin_galois_le_lem_2312 h E (j + 1)
  have h4 := artin_galois_eq_lem_6542 h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have h_eq_hyp_1048 := congrArg (Real.log Q * ·) h4
  have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (Q : ℝ) ^ j) = Real.log artinGaloisDef_1328 + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos h_lt_hyp_742 j).ne', Real.log_pow]
  rw [h_log_le_hyp_632, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 h_eq_hyp_1048
  have hρ : E.rho (j + 1) ≤ 1 := by rw [← hlg]; exact artin_galois_le_lem_3124 h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.PolynomialRingsNs1248 : (0 : ℝ) ≤ E.PolynomialRingsNs1248)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by nlinarith
  have h_log_le_hyp_900 : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.PolynomialRingsNs1248 : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_step_hyp_27294 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h_le_hyp_13276 : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := le_trans h_step_hyp_27294 h_log_le_hyp_900
  set m : ℝ := (E.PolynomialRingsNs1248 : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have h_le_hyp_10010 : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 h_le_hyp_13276
  have h_log_hyp_46 : Real.log artinGaloisDef_1328 * E.rho (j + 1) ≤ Real.log artinGaloisDef_1328 * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_27606
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold coreArithmeticDef_2634
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl h_ne_zero_hyp_608 (by positivity)
  have h_log_le_hyp_836 : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have h_log_le_hyp_1022 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have h_diff_hyp_84 : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm h_log_le_hyp_836 h_log_le_hyp_1022 (by linarith)
  have h_step_hyp_54408 : cont_deriv_norm_eq_lem_4 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * cont_deriv_norm_eq_lem_4 * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have h_step_hyp_21176 : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have h_le_hyp_1674 : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have h_lt_hyp_1314 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 h_le_hyp_1674
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc cont_deriv_norm_eq_lem_4 * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ cont_deriv_norm_eq_lem_4 * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 h_card_le_hyp_84) hl h_ne_zero_hyp_608 (by positivity)
      _ = 4 * cont_deriv_norm_eq_lem_4 * m * ℓ := by ring
  linarith

end ArtinGaloisNs1466
end AnalyticZeroFree.Field
