import Proofs.PolynomialRings.CoreArithmeticNs2454ZetaLseriesNs
import Proofs.CoreArithmetic.CoreArithmeticNs2454Below
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart6
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3914CoreArithmeticEqPart6
import Proofs.PolynomialRings.PolynomialRingsNs100PolynomialRingsEq
import Proofs.CombinatoricsGraph.PolynomialRingsNs100LogLeExp
import Proofs.CoreArithmetic.PolynomialRingsNs100CoreArithmetic1432
import Proofs.CoreArithmetic.PolynomialRingsNs100CoreArithmeticLe
import Proofs.CoreArithmetic.PolynomialRingsNs100CoreArithmeticLePart2
import Proofs.AbelianHeights.PolynomialRingsNs100NatDegExists
import Proofs.AbelianHeights.PolynomialRingsNs100LogHeightLe
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326
import Proofs.AbelianHeights.DAbelianHeightsLePart2
import Proofs.WittSubspace.DDegreesWittSubspace56
import Proofs.CoreArithmetic.DCoreArithmeticEqPart8

noncomputable section
namespace Arithmetic2.CoreArithmeticNs2454
open NumberField Polynomial D E PolynomialRingsNs100

def artinGaloisDef_10 (a N d : ℕ) : ℕ := EffectiveAbcEngine.coreArithmeticDef_868 (EffectiveAbcEngine.coreArithmeticDef_2104 EffectiveAbcEngine.coreArithmeticDef_850) (10 * d) 1 2
  (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d))

theorem abelian_heights_prop_lem_146 (a N d : ℕ) (hd : 1 ≤ d) : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d)
    (max (artinGaloisDef_10 a N d) ((10 ^ 4 * wittSubspaceDef_282 a N d ^ 8 * (artinGaloisDef_10 a N d + 1)) ^ 2))
    ((artinGaloisDef_10 a N d + 1 + 1) * wittSubspaceDef_282 a N d) := by
  have schemes_curves_prop_of_ideal_scheme_lem_152 := EffectiveAbcEngine.core_arithmetic_eq_lem_6700 PolynomialRingsNs1992.core_arithmetic_eq_lem_14550 _ (EffectiveAbcEngine.witt_subspace_le_lem_1042 @EffectiveAbcEngine.core_arithmetic_eq_lem_12134 _
    (EffectiveAbcEngine.core_arithmetic_eq_lem_4888 EffectiveAbcEngine.core_arithmetic_eq_lem_18876 (EffectiveAbcEngine.core_arithmetic_eq_lem_5848 @E.CoreArithmeticNs3914.core_arithmetic_eq_lem_8736)))
  have h5 := polynomial_rings_le_lem_652 a N d
  have h_step_hyp_24122 := polynomial_rings_le_lem_822 a N d
  have h_le_hyp_14978 : polynomialRingsDef_92 a N d ≤ wittSubspaceDef_282 a N d := le_trans (Nat.le_self_pow (by norm_num) _) (core_arithmetic_prop_lem_326.1 _)
  have h_le_hyp_11890 : wittSubspaceDef_282 a N d ≤ wittSubspaceDef_282 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_1824 : 1000 * wittSubspaceDef_282 a N d ≤ WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d) := by unfold WittSubspaceNs908.polynomialRingsDef_150; omega
  have hι : Fintype.card (WittSubspaceNs908.PolynomialRingsStruct44 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (WittSubspaceNs908.PolynomialRingsStruct392 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := schemes_curves_prop_of_ideal_scheme_lem_152 (WittSubspaceNs908.PolynomialRingsStruct44 (Fin 5 × Fin d) Unit 1) (WittSubspaceNs908.PolynomialRingsStruct392 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := polynomial_rings_eq_lem_3822 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (wittSubspaceDef_282 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact core_arithmetic_prop_lem_326.2 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem log_height_le_lem_88 (x : F) : 0 ≤ AbcStatement.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem discr_log_abs_le_lem_36 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem abelian_heights_le_lem_938 (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : 1 ≤ mvpolyPolyDiscrDef G α β lam := by
  have h₁ : 0 ≤ suppCoeffSumDef G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
  have h₂ : 0 ≤ hP_2 lam := Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
  unfold mvpolyPolyDiscrDef
  linarith [log_height_le_lem_88 α, log_height_le_lem_88 β, discr_log_abs_le_lem_36 F]
end

theorem abelian_heights_eq_lem_1446 : IsMvpolyPolyDiscrExistsPred8 fun a N d => wittSubspaceDef_244 a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := abelian_heights_le_lem_938 G α β lam
  change (((wittSubspaceDef_244 a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam < _ at hlt
  refine core_arithmetic_eq_lem_5362 combinatorics_graph_eq_lem_1054 finrank_le_lem_106 a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem mvpolyPolySuppDef_28 : ZetaLSeriesNs := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (polynomial_rings_eq_lem_874 abelian_heights_eq_lem_1446 core_arithmetic_eq_lem_774 witt_subspace_le_lem_786 (abelian_heights_prop_lem_146 a N d core_arithmetic_eq_lem_3242) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (abelian_heights_le_lem_938 G α β lam)))
  obtain ⟨hK, -, hk⟩ := IsCardLePred44 a N d ha hN core_arithmetic_eq_lem_3242
  have hc := core_arithmetic_le_lem_2192 a N d ha hN core_arithmetic_eq_lem_3242
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : Below _ _ (artinGaloisDef_10 a N d) := core_arithmetic_prop_lem_1456 core_arithmetic_eq_lem_3242 hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize artinGaloisDef_10 a N d = T at hT ⊢
  generalize wittSubspaceDef_282 a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : Below X 36 K := ⟨hK⟩
  have matrix_eq_zero_lem_168 := (((Below.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.computable_eq_lem_30 h2)).pow 2
  have hmax : Below X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (matrix_eq_zero_lem_168.mono h2 (by omega)).le⟩
  have hQ : Below X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.computable_eq_lem_30 h2).computable_eq_lem_30 h2).mul hK').mono h2 (by omega)
  exact ((((Below.mk hc).computable_eq_lem_30 h2).mul ((hmax.add h2 hQ).computable_eq_lem_30 h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_mem_hyp_3916 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_mem_hyp_3916).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem abelian_heights_eq_lem_2002 : Superelliptic := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf IsPolyCoeffNatDegLePred6 s t hst
  obtain ⟨G, α, β, lam, hD, hS, matrix_linear_exists_lem_288⟩ := abelian_heights_ne_zero_lem_50 N m a F hN ha hm f hf IsPolyCoeffNatDegLePred6
  have hT := mvpolyPolySuppDef_28 a N d F hd G α β lam hD s t (matrix_linear_exists_lem_288 s t hst)
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_abs_hyp_162 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ hU_2 f := Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (discr_log_abs_le_lem_36 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [log_height_le_lem_88 t]) (one_le_pow₀ (by linarith)))

theorem abelian_heights_eq_lem_720 : SmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, matrix_linear_exists_lem_288⟩ := abelian_heights_ne_zero_lem_314 N F hN G hG
  have hT := mvpolyPolySuppDef_28 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ hP_2 G := Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
  have hL := discr_log_abs_le_lem_36 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_14930 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast core_arithmetic_eq_lem_3242)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT h_le_hyp_14930 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_step_hyp_45552 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases matrix_linear_exists_lem_288 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [log_height_le_lem_88 t])))

end Arithmetic2.CoreArithmeticNs2454
