module
public import Proofs.Measure.MeasureZmodFilter43
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureDistNnreal8
public import Proofs.Polynomial.PolyMatrixLogLe3
public import Proofs.Measure.MeasureMatrixDet24
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegralEventually2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureFilterNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem of_nnreal_lem_56 {w : aux_sym_9833.AuxNs1686} {x : w.A.M.F} {R D e : ℝ} (h : w.aux_sym_49 x R D e) (c : ℝ≥0) :
    w.aux_sym_49 (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.aux_sym_8186 hy c, ?_⟩
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem log_finset_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : AuxNs26) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (aux_sym_5082 : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).aux_sym_181 = 0) (hx : ∀ i, w.aux_sym_49 (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.aux_sym_49 (aux_sym_4518 Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (aux_sym_9833.AuxNs1686.dist_log_le_of_nnreal_lem_2 w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [aux_sym_6440.aux_sym_1080, hx0 i, mul_zero])
    (fun i _ => of_nnreal_lem_56 (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) aux_sym_5082 one_pos rfl hΛ).1

theorem log_card_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (aux_sym_5082 : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    AuxNs207.AuxNs243 (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (c α) (J α).toAuxStruct96.toAuxStruct302)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have h_step_5195 : ∀ α, AuxNs2909 (fun o => X o α) := aux_sym_9833.of_zmod_lem_169 (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  exact log_finset_of_nnreal_lem (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ aux_sym_5082
    (fun α => (J α).mean _ (h_step_5195 α)) (fun α => AuxNs1686.aux_sym_49.mono w ((J α).approx _ (h_step_5195 α)) le_rfl le_rfl hee) hΛ

open aux_sym_4249.aux_sym_10033 in
theorem sum_le_lem_123 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : aux_sym_9833.AuxNs1686) (aux_sym_9820 : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R₀), (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) → 1 ≤ R₀ →
    w.d.D ((AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 R₀ hz).aux_sym_228.aux_sym_347 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (aux_sym_9820 v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := aux_sym_10207.aux_sym_4778.AuxNs6776.log_sum_le_lem_41
  refine ⟨45 * max C 0, by positivity, fun w aux_sym_9820 R₀ hz hfin hR => ?_⟩
  let E : aux_sym_279.AuxNs3693 w.A 3 := aux_sym_9833.matrixDetDef_37 (fun v => AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => AuxNs207.det_lem_46 _) (AuxNs207.aux_lem_11125 aux_sym_11033) aux_sym_9820 R₀ hz hfin
    (Finset.univ.sup fun v => aux_sym_109 (AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => aux_sym_109 (AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.aux_sym_10349 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [eq_of_matrix_lem_374 E.toAuxStruct29 (fun v => E.cast v)]
    simp [aux_sym_4479, E, aux_sym_9833.matrixDetDef_37, AuxNs207.aux_sym_439]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) aux_sym_11033 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : AuxNs207.auxDef_7061 aux_sym_11033 aux_sym_9820 R₀ hz = E.toAuxStruct29 := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hoff]
  have hn : ∀ v, aux_sym_2804 (E.z v) ≤ R₀ := fun v =>
    AuxNs6519.aux_le_lem_1753 w.A.mass (by positivity) (aux_sym_9833.aux_lem_5951 (hz v))
  have hS2 : ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, aux_sym_2804 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have h_step_2231 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have h_step_40054 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h_step_33788 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have h_step_51715 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have aux_sym_9176 : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, aux_sym_2804 (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := h_step_2231
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using h_step_33788
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (aux_sym_9820 v) := rfl
  have aux_sym_4918 := key
  rw [hsum] at aux_sym_4918
  change w.d.D (E.aux_sym_347 (1, 0)) ≤ _
  nlinarith [aux_sym_4918, t1, t2]

theorem aux_sym_2227 {A T G N K : ℝ} (hA : 100 ≤ A) (h_step_4202 : A ^ 40 ≤ T) (h_step_41943 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have h_step_5159 : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans h_step_4202
  have h_step_55556 := h_step_5159 6 (by norm_num)
  have aux_sym_1810 := h_step_5159 5 (by norm_num)
  have aux_sym_5044 := h_step_5159 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have h_step_49552 : 100 ≤ T := le_trans (by nlinarith [h_step_5159 1 (by norm_num)]) (h_step_5159 1 (by norm_num))
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_298 : 100 ≤ G := by linarith
  have h_step_41509 : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [h_step_5159 1 (by norm_num)]
  have h_step_43026 : N ≤ A ^ 3 := by nlinarith
  have h_step_41074 : N ≤ G := by linarith
  have aux_sym_6804 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have h_step_4652 : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_4652.le
    have h4 : A ^ 5 ≤ G := aux_sym_1810.trans h_step_41943
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) h_step_41509.le
    have aux_sym_10106 : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [aux_sym_10106] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have aux_sym_5417 : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have aux_sym_10464 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos h_step_41509 4]
  have h_step_46413 : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have h_step_12590 : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have h_step_7205 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h_step_21241 : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_step_298 (by positivity)
      have h_step_256 : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, h_step_46413⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have aux_sym_4271 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_6804.le h_step_41074 3
    have h_step_8519 : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have h_step_21241 : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right h_step_298 (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ aux_sym_4786.ne', one_mul, one_div]

end aux_sym_10207.MeasureFilterNs4
