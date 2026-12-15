module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680Part2
import Proofs.CoreArithmetic.CoreArithmeticNs700ExpAbsLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)]
  [∀ v, Fintype (Wo v)]

private theorem compact_abs_le_lem_8 (C : MinimalFlatLiouvilleBundle) (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 l) continuous_const

private theorem norm_sum_le_lem_104 (y : V → EuclideanPlaneR2) (m : ℕ) (s : WittSubspaceNs64 V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (norm_sum_le_lem_144 y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem core_arithmetic_le_of_abs_lem_50 {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (val_fld_5832 : M ≤ B)
    (hφ : φ * M ≤ D * B) (h_ne_zero_hyp_34 : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans val_fld_5832
  have h_lt_hyp_468 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg h_ne_zero_hyp_34 hM.le)
    (abs_nonneg C)) (mul_nonneg h_lt_hyp_468 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg h_lt_hyp_468 hB),
    mul_le_mul_of_nonneg_left val_fld_5832 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem core_arithmetic_le_lem_4134 {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (h_lt_hyp_82 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have matrix_linear_exists_lem_1318 : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) h_lt_hyp_82)
  have hA : 0 < t * (ν * B) := mul_pos matrix_linear_exists_lem_1318 (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) matrix_linear_exists_lem_1318.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) matrix_linear_exists_lem_1318.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem core_arithmetic_prop_of_log_prime_lem_2 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) {ord : V → ℕ} {h : ℝ} (hh : CoreArithmeticNs1902 T ord h)
    {h_eq_hyp_66 c : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66) (h_step_hyp_7972 : MatrixLinearReductionNs T y (C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (core_arithmetic_eq_lem_4396 (U ℓ) y) ≤ C.F.val (core_arithmetic_eq_lem_4396 T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.PolynomialRingsNs1990 y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases h_le_hyp_6554 : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      CoreArithmeticNs700.log_sum_le_of_prime_lem_28 hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [h_le_hyp_6554 ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at h_le_hyp_6554
  obtain ⟨h_prime_hyp, h_ne_zero_hyp_1496, hU₀⟩ := h_le_hyp_6554
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (convex_measure_le_lem_3032 y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have h_lt_hyp_1032 : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.PolynomialRingsNs1990 y * Real.log 4 ≤ C.F.val (core_arithmetic_eq_lem_4396 T y) := by
    linarith [(hU h_prime_hyp h_ne_zero_hyp_1496).2.2 hU₀, C.F.toLogPlacedTensorCost.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (U h_prime_hyp) y),
      mul_le_mul_of_nonneg_right hκ.2.le h_lt_hyp_1032.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min val_fld_4128 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨h_le_hyp_10680, h_step_hyp_14102⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.norm_exists_lem_222 (core_arithmetic_eq_lem_4396 T y) hε
  have hn₁ : 1 ≤ CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo := CoreArithmeticNs700.log_le_lem_1578
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, h_step_hyp_23374, h_lt_hyp_968, hcov⟩ := CoreArithmeticNs700.core_arithmetic_prop_lem_2340 h0 y hR hc (compact_abs_le_lem_8 C L δ)
    (fun G hG => h_step_hyp_7972 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (core_arithmetic_eq_lem_4396 T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, h_le_hyp_7532, h_le_hyp_12816, h_lt_hyp_2136, diff_on_diff_exists_lem_8⟩ :=
    CoreArithmeticNs700.log_le_lem_350 (Flat.PolynomialRingsNs1990 (CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m)) hε h_lt_hyp_968 r
  obtain ⟨a, ha, h_step_hyp_33234⟩ := hcov ν h_le_hyp_7532
  obtain ⟨i₀, -⟩ := h_step_hyp_33234 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (WittSubspaceNs64 V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [coreArithmeticDef_986] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, h_step_hyp_45322⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have h_le_hyp_8874 : (1 : ℝ) ≤ ν := by exact_mod_cast h_le_hyp_12816
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (WittSubspaceNs64 V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast card_le_lem_232 m
  obtain ⟨H, hH⟩ := CoreArithmeticNs700.core_arithmetic_prop_of_prime_lem_14 (C.IsMvpolyPolySuppLePred16 _ C.mem) hT h0 y hh hR hS hU h_lt_hyp_1032.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le diff_on_diff_exists_lem_8
    (core_arithmetic_le_of_abs_lem_50 (C := K₀) (n₁ := CoreArithmeticNs700.IsLogCardSumLePred6 MatrixLinearNs2716 Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) h_le_hyp_8874 hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast h_lt_hyp_2136.trans ν.le_succ)
  refine core_arithmetic_le_lem_4134 h_step_hyp_45322 hM (by positivity) (by linarith) (by positivity) h_le_hyp_8874 (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (convex_measure_le_lem_3032 _)).trans (diff_on_diff_exists_lem_8 ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.sum_eq_of_has_deriv_lem fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ core_arithmetic_prop_lem_1840 hT hθ)
      (by exact (CoreArithmeticNs1646.sum_eq_lem_510 a i₀).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (ha i₀).2)
      (fun u => by rw [h_step_hyp_45322]; exact norm_sum_le_lem_104 y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le h_le_hyp_8874 hn₁))
      (CoreArithmeticNs700.core_arithmetic_prop_lem_1758 a h_lt_hyp_2136 fun s => t • CoreArithmeticNs700.IsCoreArithmeticEqPred2018 y m s) hS
      (fun G hG h_eq_hyp_9156 => ?_) hH)
  obtain ⟨i, hi⟩ := h_step_hyp_33234 G ⟨hG, h_eq_hyp_9156⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.IsMvpolyPolySuppLePred16 G hG _ t ht.le).symm.trans_le (G.toLogPlacedTensorCost.tensor_liouville_le_lem_38 a _ i))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
