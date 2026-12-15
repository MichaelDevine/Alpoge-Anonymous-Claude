module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680
import Proofs.CoreArithmetic.CoreArithmeticNs700ExpAbsLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)]

private theorem compact_abs_le_lem_8 (C : MinimalFlatLiouvilleBundle) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 l) continuous_const

omit [DecidableEq V] in
private theorem norm_sum_le_lem_56 (y : V → EuclideanPlaneR2) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem norm_sum_le_lem_104 (y : V → EuclideanPlaneR2) (m : ℕ) (s : WittSubspaceNs64 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m s‖ ≤ 1 := by
  have hρ := norm_sum_le_lem_56 y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_sum_le_lem_144 y s.1).trans (by gcongr; linarith)

private theorem core_arithmetic_le_of_abs_lem_50 {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (val_fld_5832 : M ≤ B) (hφ : φ * M ≤ D * B) (h_ne_zero_hyp_34 : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have h_lt_hyp_468 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans val_fld_5832
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (val_fld_5832.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg h_lt_hyp_468 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem core_arithmetic_le_lem_4134 {A f abelian_heights_eq_lem_3072 ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (val_fld_2332 : 8 * ε ≤ abelian_heights_eq_lem_3072) (hf : abelian_heights_eq_lem_3072 ≤ f)
    (he : e ≤ ε * A) (matrix_linear_eq_zero_lem_1192 : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - abelian_heights_eq_lem_3072 + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left val_fld_2332 hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem core_arithmetic_prop_of_log_prime_lem_2 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlaneR2) {ord : V → ℕ} {h : ℝ} (hh : CoreArithmeticNs1902 T ord h) {h_eq_hyp_66 c : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66)
    (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (core_arithmetic_eq_lem_4396 (U ℓ) y) ≤ C.F.val (core_arithmetic_eq_lem_4396 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.PolynomialRingsNs1990 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases core_arithmetic_eq_lem_7230 : ∀ ℓ ∈ S, U ℓ = 0
  · have := CoreArithmeticNs700.log_sum_le_of_prime_lem_28 hT h0 hh hS fun ℓ hℓ x => by simpa [core_arithmetic_eq_lem_7230 ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.PolynomialRingsNs1990 y * Real.log 4 := mul_nonneg (convex_measure_le_lem_3032 y) (Real.log_nonneg (by norm_num))
  have h_lt_hyp_1032 : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.PolynomialRingsNs1990 y * Real.log 4 ≤ C.F.val (core_arithmetic_eq_lem_4396 T y) := by
    obtain ⟨ℓ, hℓ, coeff_ne_zero_of_val_lem⟩ := by simpa only [not_forall] using core_arithmetic_eq_lem_7230
    linarith [(hU ℓ hℓ).2.2 coeff_ne_zero_of_val_lem, C.F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (U ℓ) y), mul_le_of_le_one_left h_lt_hyp_1032.le hκ.2.le]
  obtain ⟨ε, hε, h_le_hyp_10680, val_fld_2332⟩ : ∃ ε > 0, ε ≤ h_eq_hyp_66 ∧ 8 * ε ≤ κ * η - Flat.PolynomialRingsNs1990 y * Real.log 4 :=
    ⟨min h_eq_hyp_66 ((κ * η - Flat.PolynomialRingsNs1990 y * Real.log 4) / 8), lt_min val_fld_4128 (by linarith), min_le_left _ _,
      by linarith [min_le_right h_eq_hyp_66 ((κ * η - Flat.PolynomialRingsNs1990 y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.norm_exists_lem_222 (core_arithmetic_eq_lem_4396 T y) hε
  have hρ := norm_sum_le_lem_56 y
  have hn₁ := CoreArithmeticNs700.log_le_lem_1578 (MatrixLinearNs2716 := MatrixLinearNs2716) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, h_step_hyp_23374, h_lt_hyp_968, hcov⟩ := CoreArithmeticNs700.core_arithmetic_prop_lem_2340 h0 y hR hc (compact_abs_le_lem_8 C L δ) (s := C.F.val (core_arithmetic_eq_lem_4396 T y) - 2 * ε)
    (fun G hG => h_step_hyp_7972 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, diff_on_diff_exists_lem_8⟩ := CoreArithmeticNs700.log_le_lem_350 (Flat.PolynomialRingsNs1990 (CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m)) hε h_lt_hyp_968 r
  obtain ⟨a, ha, zmodDef_48⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := zmodDef_48 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have val_fld_5832 : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have h_le_hyp_8874 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (WittSubspaceNs64 V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast card_le_lem_232 (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (WittSubspaceNs64 V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  obtain ⟨H, happ⟩ := CoreArithmeticNs700.core_arithmetic_prop_of_prime_lem_14 (C.IsMvpolyPolySuppLePred16 _ C.mem) hT h0 y hh hR hS hU h_lt_hyp_1032.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) matrix_linear_exists_lem_1318.le diff_on_diff_exists_lem_8 (core_arithmetic_le_of_abs_lem_50 (C := C₀) hM val_fld_5832 hφ (by positivity) (by positivity) h_le_hyp_8874 hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (core_arithmetic_eq_lem_4396 T y) - 2 * ε)) _ _ S
    (Integral.sum_eq_of_has_deriv_lem fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ core_arithmetic_prop_lem_1840 hT hθ)
    ((CoreArithmeticNs1646.sum_eq_lem_510 a i₀).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (ha i₀).2) (norm_sum_le_lem_104 y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le h_le_hyp_8874 hn₁)) (CoreArithmeticNs700.core_arithmetic_prop_lem_1758 a hr _) hS
    (fun G hG h_eq_hyp_9156 => by
      obtain ⟨i, hi⟩ := zmodDef_48 G ⟨hG, h_eq_hyp_9156⟩
      refine le_trans ?_ (C.IsMvpolyPolySuppLePred16 G hG (core_arithmetic_eq_lem_4396 (sum_eq_of_has_deriv_lem a) (CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m)) t matrix_linear_exists_lem_1318.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.tensor_liouville_le_lem_38 a _ i)) matrix_linear_exists_lem_1318.le) happ
  refine core_arithmetic_le_lem_4134 (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε val_fld_2332 hf ?_
    (e' := t * (Flat.PolynomialRingsNs1990 (CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (convex_measure_le_lem_3032 _)).trans (diff_on_diff_exists_lem_8 ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) val_fld_5832)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) matrix_linear_exists_lem_1318.le).trans_eq (by ring)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
