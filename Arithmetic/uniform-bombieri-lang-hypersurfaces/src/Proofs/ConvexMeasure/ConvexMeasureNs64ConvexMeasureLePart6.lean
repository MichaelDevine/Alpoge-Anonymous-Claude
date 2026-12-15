module

public import Proofs.MatrixLinear.ConvexMeasureNs64MatrixLinearLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem convex_measure_le_lem_2344 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    logDef_2 C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc logDef_2 C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold logDef_2; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem convex_measure_prop_lem_1652 {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.MatrixLinearNs2764 (primeDef (Q, 1)) :=
  matrix_linear_prop_lem_318 E.toData2 (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem log_sum_le_lem_76 (hA : IsLogLePred30 d C) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) +
      (k + 1) * logDef_2 C k R E.H := by
  obtain ⟨main, artin_galois_prop_lem_1946, -⟩ := hA.val_fld_4950 E R (Q, 1) (.triv A) hR isCoprime_one_right (convex_measure_prop_lem_1652 E hg hQ)
    (by simp [MatrixLinearNs110.ConvexMeasureNs.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have h_sum_hyp_164 : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [MatrixLinearNs110.WittSubspaceNs624.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => artin_galois_prop_lem_1946 v
  rw [h_sum_hyp_164] at main
  simp only [d.convex_measure_eq_zero_lem_158, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

theorem log_sum_eventually_lem_4 (hA : IsLogLePred30 d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [convex_measure_eventually_lem_46 (8 * C), convex_measure_eventually_lem_46 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (log_sum_le_lem_76 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logDef_2 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logDef_2
    positivity
  calc (k + 1) * logDef_2 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact convex_measure_le_lem_2344 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

def convexMeasureDef_222 {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.ConvexMeasureReductionNs2 (z v)) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) :
    MatrixLinearNs110.WittSubspaceNs624 A k where
  toData2 := injDef_72 (fun v w h => by simpa [coreArithmeticDef_22, Fin.ext_iff] using h) z R hz
  submoduleZmodDef_2 v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include h₀

theorem convex_measure_dvd_of_log_lem (C₁ : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [convex_measure_le_lem_436 h₀, convex_measure_eventually_lem_42 (2 * C₁ + 2), convex_measure_le_lem_3066 1 2, convex_measure_le_lem_2518] with s hn hC h2 ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ k Q hQ hk diff_on_diff_exists_lem_8
  have hl : 0 < s.lam := by linarith
  have matrix_eq_zero_lem_168 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, ConvexMeasureNs2124 (s.convexMeasureDef_126 2) fun p : PolynomialRingsNs922 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine ConvexMeasureNs2124.polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 (by omega) ?_
    have core_arithmetic_eq_lem_15176 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans h_le_hyp_4776)
    have abs_sum_le_lem_246 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.convexMeasureDef_126 2 * s.J ^ 9 := by
      rw [Sc.convexMeasureDef_126, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num)
    have h₃ : 0 ≤ s.convexMeasureDef_126 2 := by unfold Sc.convexMeasureDef_126; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.convexMeasureDef_126 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (ConvexMeasureNs2124.convex_measure_eq_lem_962 one).mono ?_ fun _ h => h
  calc k * s.convexMeasureDef_126 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.convexMeasureDef_126; gcongr
    _ = s.convexMeasureDef_126 1 := by unfold Sc.convexMeasureDef_126; field_simp

include hA
theorem ideal_mem_lem_230 : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs2026.ConvexMeasureNs836 z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧ d.D z ≤ lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 1) fun p : PolynomialRingsNs922 C₀ s.J => ∀ a b, dist (A.primeDef_126 p.1 z) (zmodDef_76 s.IsConvexMeasureLePred s.lam • (a ⊞₂ b)) ≤
        lo s.IsConvexMeasureLePred s.lam * (dist (A.primeDef_126 p.1 y₁) a + dist (A.primeDef_126 p.1 y₂) b) + 3 := by
  obtain ⟨C', prod_prop_lem⟩ := convex_measure_le_lem_2242 hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [prod_prop_lem, convex_measure_le_lem_3912, convex_measure_le_lem_3816 8 1, convex_measure_le_lem_2518] with s prod_prop_lem hw h_dvd_hyp_98 ⟨ht, core_arithmetic_prop_lem_1342, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ h_le_hyp_11480 h_le_hyp_440
  rw [pow_one] at prod_prop_lem h_dvd_hyp_98
  have hlo : 0 ≤ lo s.IsConvexMeasureLePred s.lam := by linarith [hw.convex_measure_le_lem_1784]
  have e : (zmodDef_76 s.IsConvexMeasureLePred s.lam : ℝ) = lo s.IsConvexMeasureLePred s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, h_step_hyp_26672⟩ := prod_prop_lem y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) h_le_hyp_11480 h_le_hyp_440
  obtain ⟨z, fin, IsConvexMeasureLePred64, hD, sum_ne_zero_of_abs_lem, mean⟩ := (hw₀.smul hA (zmodDef_76 s.IsConvexMeasureLePred s.lam)).convex_measure_prop_lem hA one_pos
    (Nat.le_ceil (zmodDef_76 s.IsConvexMeasureLePred s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, convex_measure_iff_lem_166.1 IsConvexMeasureLePred64, ?_, by simpa using mean, e ▸ hD, h_step_hyp_26672.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.IsConvexMeasureLePred s.lam * s.convexMeasureDef_126 1 ≤ 1 := by
      rw [Sc.convexMeasureDef_126, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (convex_measure_le_lem_2554 p.1 _ _).trans sum_ne_zero_of_abs_lem
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (convex_measure_eq_lem_7224 _ _ a b))
    have h₅ := dist_triangle (A.primeDef_126 p.1 z) (zmodDef_76 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 w) (zmodDef_76 s.IsConvexMeasureLePred s.lam • (a ⊞₂ b))
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

theorem log_sum_le_lem_74 (C₁ : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    ConvexMeasureNs2124 (2 * s.convexMeasureDef_126 1) fun p => ∀ x, dist (A.primeDef_126 p.1 ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))))
      ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) x Q)) ≤ ∑ v, dist (A.primeDef_126 p.1 (z v)) ((𝒮 p).convexMeasureDef_4 (x v)) + 1 := by
  filter_upwards [convex_measure_le_of_log_sum_lem hA h₀ 5, convex_measure_dvd_of_log_lem h₀ C₁, convex_measure_lt_lem_288, convex_measure_le_lem_2518]
    with s h_step_hyp_26934 hdvd ⟨_, _, _, anti⟩ ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ 𝒮 k z R Q hf hz hQ hk hR diff_on_diff_exists_lem_8 hD
  have hl : 2 ≤ s.lam := ht.trans core_arithmetic_prop_lem_1342
  have PolynomialRingsNs1248 : ((convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, convexMeasureDef_222, injDef_72]
    rw [this, Nat.cast_mul]
    gcongr
  have h_step_hyp_26934 := h_step_hyp_26934 (convexMeasureDef_222 z R hf hz) (PolynomialRingsNs1248.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (h_step_hyp_26934.core_arithmetic_eq_lem_264 (hdvd k Q hQ hk diff_on_diff_exists_lem_8)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_le_hyp_4776.trans (this.trans p.2.1))
    let D := injDef_72 (M := (A.res p.1).M) (inj_eq_lem_146 _ p.1 hkp) (fun v => A.primeDef_126 p.1 (z v)) R
      fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 _ (hz v)
    have off : D.MatrixLinearNs2764 ((Q : ℤ), (1 : ℤ)) := matrix_linear_prop_lem_318 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := core_arithmetic_le_lem_2512 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.convexMeasureDef_126 5 ≤ 1 := by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((convexMeasureDef_222 z R hf hz).H : ℝ) * (convexMeasureDef_222 z R hf hz).PolynomialRingsNs1248 ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
