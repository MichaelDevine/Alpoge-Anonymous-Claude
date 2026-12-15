module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.PolynomialRings.CorollariesPolynomialRings170
public import Proofs.PolynomialRings.CorollariesAbsEq1292

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Polynomial AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

variable {F : Type} [Field F] [NumberField F]

private lemma mvpoly_poly_val_le_lem_4 {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma val_eq_of_prime_spectrum_coeff_lem_2 {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (h_step_hyp_22856 : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) h_step_hyp_22856
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (mvpoly_poly_val_le_lem_4 hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (mvpoly_poly_val_le_lem_4 hw ha)))

private lemma abelian_heights_le_lem_396 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.log_le_lem_14 le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.tensor_liouville_le_lem_8 (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.tensor_liouville_le_lem_8 (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.tensor_liouville_le_lem_8 h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem abelian_heights_eq_lem_1082 : IsAbelianHeightsEqPred668 := by
  classical
  intro G G' hL h_step_hyp_61488 hNe h_step_hyp_52754 hDiv h_step_hyp_30744 h_step_hyp_20032 g F _ _ d f β i P Q hd hf hβ hi h_step_hyp_1450 hPQ hcop
  have hG := hL.1
  set T := polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i) with h_step_hyp_58650
  set B := polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1) with h_step_hyp_36818
  obtain ⟨h_le_hyp_12414, h_step_hyp_18248⟩ := h_step_hyp_52754 g F d f β i hf hβ hi
  have hPb : MatrixLinearNs1500 (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) h_le_hyp_12414 h_step_hyp_1450 ⟨Q, hPQ⟩
  have hQb : MatrixLinearNs1500 (G (G (G g))) Q :=
    h_step_hyp_20032 (G (G g)) F P Q h_step_hyp_1450.ne_zero hPb (hPQ ▸ h_le_hyp_12414.mono (hG.core_arithmetic_le_lem_262 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    h_step_hyp_30744 (G (G (G g))) F P Q (hPb.mono (hG.core_arithmetic_le_lem_262 1 _)) hQb hcop
  obtain ⟨tensorLiouvilleDef_56, w₂, hu₂, hw₂, hb₂⟩ := h_step_hyp_30744 (G g) F T B h_le_hyp_12414 h_step_hyp_18248 (coprime_prop_lem_24 f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.core_arithmetic_le_lem_2330 hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, tensorLiouvilleDef_56, w₂]
  have hp : ∀ j, MatrixLinearNs1500 K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact h_step_hyp_18248.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun det_deriv_eq_lem_6 => (p det_deriv_eq_lem_6.1).coeff det_deriv_eq_lem_6.2
  have h_card_le_hyp_222 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have h_le_hyp_6784 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, h_step_hyp_25010⟩ := h_step_hyp_61488 F Y K h_le_hyp_6784
  refine ⟨S, ?_, fun v core_arithmetic_eq_lem_15176 a ha hPa h_step_hyp_2240 => ?_⟩
  · calc primeSpectrumIdealNormIdealDef_10 S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast abelian_heights_le_lem_396 hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (h_step_hyp_25010 v core_arithmetic_eq_lem_15176 _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    val_eq_of_prime_spectrum_coeff_lem_2 hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have h_step_hyp_35408 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have h_step_hyp_42998 : v.valuation F (B.eval a) = 1 :=
    val_eq_of_prime_spectrum_coeff_lem_2 hb₂ (hint 4) (hint 5) (hint 1) ha (h_step_hyp_35408 ▸ hPa)
  have hx := abs_eq_lem_1292 F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, h_step_hyp_36818, mvpoly_poly_eq_lem_2026]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, h_step_hyp_58650, mvpoly_poly_eq_lem_2026]
    simp [mvpolyPolyDef_956]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at h_step_hyp_42998
  refine ⟨by rw [SchemesCurvesNs516, h₀, h₁, h_step_hyp_42998, h_step_hyp_35408]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, h_step_hyp_42998, div_one, h_step_hyp_35408]
  exact h_step_hyp_2240 y hy

end Corollaries.AbelianHeightsNs156
