import Proofs.PolynomialRings.CurveHeightsZetaLseriesNs
import Proofs.PolynomialRings.CurveHeightsPolynomialRings538
import Proofs.AbelianHeights.CoreArithmeticNs2454ArtinGalois10

noncomputable section
namespace Arithmetic2.CurveHeights
open NumberField Polynomial D E
open PolynomialRingsNs100 (wittSubspaceDef_282 wittSubspaceDef_244 MvpolyPolyDiscrStruct polynomial_rings_eq_lem_3822 core_arithmetic_eq_lem_5362 combinatorics_graph_eq_lem_1054 IsCardLePred44 core_arithmetic_le_lem_2192
  abelian_heights_ne_zero_lem_50 abelian_heights_ne_zero_lem_314)
open CoreArithmeticNs2454 (Below log_height_le_lem_88 discr_log_abs_le_lem_36 abelian_heights_le_lem_938)

def polynomialRingsDef_1244 (a N d : ℕ) : ℕ :=
  EffectiveAbcEngine.coreArithmeticDef_850 2 (polynomialRingsDef_524 (10 * d) 1 2 (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d)))
def cardSuppSumDef (a N d : ℕ) : ℕ := IsMvpolyPolyCardLePred12 (10 * d) 1 2 (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d))

theorem abelian_heights_prop_lem_146 (a N d : ℕ) (hd : 1 ≤ d) : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d)
    (max (max (polynomialRingsDef_1244 a N d) (cardSuppSumDef a N d)) ((10 ^ 4 * wittSubspaceDef_282 a N d ^ 8 * (cardSuppSumDef a N d + 1)) ^ 2))
    ((cardSuppSumDef a N d + 1 + 1) * wittSubspaceDef_282 a N d) := by
  have h5 := polynomial_rings_le_lem_652 a N d
  have h_step_hyp_24122 := polynomial_rings_le_lem_822 a N d
  have h_le_hyp_14978 : polynomialRingsDef_92 a N d ≤ wittSubspaceDef_282 a N d := le_trans (Nat.le_self_pow (by norm_num) _) (core_arithmetic_prop_lem_326.1 _)
  have h_le_hyp_11890 : wittSubspaceDef_282 a N d ≤ wittSubspaceDef_282 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_1824 : 1000 * wittSubspaceDef_282 a N d ≤ WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d) := by unfold WittSubspaceNs908.polynomialRingsDef_150; omega
  have hι : Fintype.card (WittSubspaceNs908.PolynomialRingsStruct44 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (WittSubspaceNs908.PolynomialRingsStruct392 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := polynomial_rings_prop_of_card_lem_10 (WittSubspaceNs908.PolynomialRingsStruct44 (Fin 5 × Fin d) Unit 1) (WittSubspaceNs908.PolynomialRingsStruct392 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (WittSubspaceNs908.polynomialRingsDef_150 (wittSubspaceDef_282 a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := polynomial_rings_eq_lem_3822 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (wittSubspaceDef_282 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact core_arithmetic_prop_lem_326.2 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem polynomial_rings_prop_lem_1362 {a N d J₀ Q : ℕ} (hO : MvpolyPolyDiscrStruct4 d (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_92 a N d) J₀ Q) :
    MvpolyPolyDiscrStruct a N d (wittSubspaceDef_244 a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (abelian_heights_le_lem_938 G α β lam)
  change AbcStatement.ht t ≤ ((wittSubspaceDef_244 a N d * (Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam + (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ ((wittSubspaceDef_244 a N d * (Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have h_lt_hyp_1466 : (J₀ : ℝ) ≤ AbcStatement.ht t := by linarith
  have hc : ((wittSubspaceDef_244 a N d * (Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam < AbcStatement.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, ArtinGaloisNs1534, m0, z, h_step_hyp_50668, M, h_le_hyp_4674, h_le_hyp_6572, h_le_hyp_8702, hz, hρ, hnx, hγ, prop_fld_1538, hMk, hp⟩ :=
    core_arithmetic_eq_lem_5362 combinatorics_graph_eq_lem_1054 finrank_le_lem_106 a N d J₀ Q F hd G α β lam hD s t hst hc h_lt_hyp_1466
  obtain ⟨p, hpp, σ, h_not_hyp_164, hkp, -, core_arithmetic_eq_lem_15176⟩ := hO F hd J z (rho ArtinGaloisNs1534 m0) (fun _ => 0) (fun _ => polynomial_rings_ne_zero_lem_12 a N + 1)
    (fun l => h_step_hyp_50668 * wt a l) (fun _ => d * polynomial_rings_ne_zero_lem_12 a N * h_step_hyp_50668) M h_le_hyp_4674 h_le_hyp_6572 hz hρ
    (fun j _ => ⟨le_trans (polynomial_rings_le_lem_1336 a N) (polynomial_rings_le_lem_242 a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_le_hyp_8702, hγ⟩)
    prop_fld_1538 hMk
  have hk : polynomialRingsDef_192 a N < p := lt_of_le_of_lt (polynomial_rings_le_lem_242 a N d) hkp
  obtain ⟨ArtinGaloisNs636, h_eq_hyp_7670, coeff_ne_zero_of_val_lem⟩ := witt_subspace_le_lem_786 a N d (polynomialRingsDef_92 a N d) p σ ArtinGaloisNs1534 m0 z h_step_hyp_50668 h_le_hyp_8702 (polynomial_rings_le_lem_148 a N d) fun i => by
    obtain ⟨α', β', h_step_hyp_60558, h_step_hyp_46990, h_ne_zero_hyp_1494, matrix_linear_le_lem_662, hxz, hx, hm, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp p (σ i) h_not_hyp_164 hkp
    exact core_arithmetic_eq_lem_774 a N p hk (ArtinGaloisNs1534.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' h_step_hyp_60558 h_step_hyp_46990 h_ne_zero_hyp_1494 matrix_linear_le_lem_662 hxz
      hx hm matrix_linear_eq_of_mvpoly_poly_lem_12
  exact coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15176 ArtinGaloisNs636 h_eq_hyp_7670)

theorem polynomial_rings_prop_lem_316 {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : Below X 288 (2 * k + 2)) :
    Below X (3100000000000000 * d) (EffectiveAbcEngine.coreArithmeticDef_850 2 (polynomialRingsDef_524 (10 * d) 1 2 k)) ∧
      Below X (154000000 * d) (IsMvpolyPolyCardLePred12 (10 * d) 1 2 k) := by
  have h_le_hyp_10858 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : Below X (527040 * d) (MatrixLinearNs1664.coreArithmeticDef_2322 (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : Below X 4608 (EffectiveAbcEngine.coreArithmeticDef_2032 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := CoreArithmeticNs2454.core_arithmetic_prop_lem_2716 hd hX hE
  have ho : E.CoreArithmeticNs3914.coreArithmeticDef_50 2 * 530 = 1198860 := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50 E.coreArithmeticDef_1512
    norm_num
  unfold IsMvpolyPolyCardLePred12 polynomialRingsDef_524 polynomialRingsDef_632 polynomialRingsDef_538 EffectiveAbcEngine.coreArithmeticDef_850
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize MatrixLinearNs1664.coreArithmeticDef_2322 (10 * d) 1 2 k = R at hR ⊢
  generalize EffectiveAbcEngine.coreArithmeticDef_2604 (50 * d) 2 (EffectiveAbcEngine.coreArithmeticDef_2032 1 k) = D at hD ⊢
  have hm := (Below.const (a := 100) h_le_hyp_10858 2 (by norm_num)).mul (((hR.computable_eq_lem_30 h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((Below.const (a := 3) h_le_hyp_10858 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).computable_eq_lem_30 h2).mul hR).mono h2 (by omega)⟩

theorem mvpolyPolySuppDef_28 : ZetaLSeriesNs := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := IsCardLePred44 a N d ha hN core_arithmetic_eq_lem_3242
  have hc := core_arithmetic_le_lem_2192 a N d ha hN core_arithmetic_eq_lem_3242
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨matrix_eq_zero_lem_168, hQ⟩ : Below _ _ (polynomialRingsDef_1244 a N d) ∧ Below _ _ (cardSuppSumDef a N d) := polynomial_rings_prop_lem_316 core_arithmetic_eq_lem_3242 hX ⟨hk⟩
  have h := polynomial_rings_prop_lem_1362 (abelian_heights_prop_lem_146 a N d core_arithmetic_eq_lem_3242) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX matrix_eq_zero_lem_168 hQ ⊢
  generalize polynomialRingsDef_1244 a N d = J at matrix_eq_zero_lem_168 h
  generalize cardSuppSumDef a N d = Q at hQ h
  generalize wittSubspaceDef_282 a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : Below X 36 K := ⟨hK⟩
  have hS := (((Below.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hQ.computable_eq_lem_30 h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (abelian_heights_le_lem_938 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((Below.mk hc).mul ((((hQ.computable_eq_lem_30 h2).computable_eq_lem_30 h2).mul hK').computable_eq_lem_30 h2)).mono h2 (by omega)).le
  · exact max_le (max_le (matrix_eq_zero_lem_168.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le) (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (h_mem_hyp_3916 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := CoreArithmeticNs2454.transfer (T := T - B) (h := h - X ^ k * B) hX hH hL h_mem_hyp_3916 hY he hS (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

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
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (discr_log_abs_le_lem_36 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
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
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT h_le_hyp_14930 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_step_hyp_45552 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases matrix_linear_exists_lem_288 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [log_height_le_lem_88 t])))

end Arithmetic2.CurveHeights
