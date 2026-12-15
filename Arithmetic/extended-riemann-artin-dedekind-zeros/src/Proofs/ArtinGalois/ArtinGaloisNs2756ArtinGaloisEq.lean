module

public import Proofs.ArtinGalois.ArtinGaloisNs2756Prod134

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open MatrixLinearNs2214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_7424 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (artin_galois_le_lem_2990 k b) ⊕ Fin (k * b)) ≃ Fin (artin_galois_le_lem_2990 k (2 * b)),
      polynomialRingsDef_682 h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).convex_measure_eq_lem_4092 ((polynomialRingsDef_682 h E u b).convex_measure_eq_lem_4092 (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (matrixDef_274 L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply CoreArithmeticNs170.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [artin_galois_le_lem_2990])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) c) →
      polynomialRingsDef_682 h E u c = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E c)) (⨅ v, artinGaloisDef_408 E u v (c : ℤ) (artin_galois_le_lem_2990 k c)) := fun c hc => by
    unfold polynomialRingsDef_682
    rw [artin_galois_eq_lem_8622 h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have h_exists_hyp_214 : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have h_le_hyp_9800 : ∀ v, artinGaloisDef_408 E u v ((2 * b : ℕ) : ℤ) (artin_galois_le_lem_2990 k (2 * b)) ≤ ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) Z (artin_galois_le_lem_2990 k (2 * b)) :=
    fun v => matrix_linear_le_of_matrix_lem_8 (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixDef_356 E b) y ∈ (artinGaloisDef_408 E u v ((2 * b : ℕ) : ℤ) (artin_galois_le_lem_2990 k (2 * b))).1 := fun v y => by
    rw [artin_galois_eq_lem_6738 E hk, core_arithmetic_eq_lem_24950]
    have hle := artin_galois_le_lem_556 E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have val_fld_588 : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixDef_356 E b) y ∈ (ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) Z (artin_galois_le_lem_2990 k (2 * b))).1 := fun v y => by
    rw [artin_galois_eq_lem_6738 E hk, core_arithmetic_eq_lem_24950]
    have hle := artin_galois_le_lem_556 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (artin_galois_le_lem_2990 k b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixDef_300 E b) y ∈ (ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) Z (artin_galois_le_lem_2990 k (2 * b))).1 := fun v y => by
    rw [matrix_eq_lem_80 E hk, core_arithmetic_eq_lem_24950]
    have hle := artin_galois_le_lem_646 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (artin_galois_le_lem_2990 k b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixDef_300 E b) y ∈ (artinGaloisDef_408 E u v ((2 * b : ℕ) : ℤ) (artin_galois_le_lem_2990 k (2 * b))).1 ↔
        arithmeticAction h.W.M.W (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) y ∈ (artinGaloisDef_408 E u v (b : ℤ) (artin_galois_le_lem_2990 k b)).1 :=
    fun v y => by
      rw [matrix_eq_lem_80 E hk, core_arithmetic_eq_lem_24950, ← artin_galois_eq_lem_3900 E hk h₀ u b v, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  have val_fld_2980 : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, arithmeticAction h.W.M.W (matrixDef_312 E b) y ∈ (ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 (E.g v) Z (artin_galois_le_lem_2990 k (2 * b))).1) → y = 0 := by
    intro y H
    let CoreArithmeticNs626 : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem (fun m : Fin (k * b) => prodDef_134 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have matrix_eq_zero_lem_168 : ∀ v, arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixMatrixDef_86 (E.g v) b (k * b)) (arithmeticAction h.W.M.W CoreArithmeticNs626 y) = 0 := fun v => by
      have h1 := H v
      rw [artin_galois_eq_lem_5244 E hk, core_arithmetic_eq_lem_24950, ← CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, artin_galois_eq_of_mono_lem_4 E h₀ b v h_exists_hyp_214,
        ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_of_det_mono_lem_6 (E.det v) h_exists_hyp_214 (q := b) (by simp [Z]) (k * b),
        matrix_linear_eq_lem_13534 (U := Z) (q := b) (fun j hj => by simp [Z, hj]), CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := matrix_linear_eq_zero_of_matrix_det_lem_28 E.g E.det E.IsMatrixLePred24 b (k * b) (by simp [mul_comm]) _ matrix_eq_zero_lem_168
    refine matrix_linear_eq_zero_of_matrix_lem CoreArithmeticNs626 (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [CoreArithmeticNs626, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [CoreArithmeticNs626, ConvexMeasureNs2026.MatrixLinearNs254.det_ne_zero_of_lin_indep_lem]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (poly_coeff_ne_zero_lem_2 E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (artin_galois_le_lem_2990 k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, arithmeticAction h.W.M.W (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E (2 * b)) : Matrix (Fin (artin_galois_le_lem_2990 k (2 * b))) (Fin (artin_galois_le_lem_2990 k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (artinGaloisDef_408 E u v ((2 * b : ℕ) : ℤ) (artin_galois_le_lem_2990 k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).convex_measure_eq_lem_4092 ((CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b))
        (⨅ v, artinGaloisDef_408 E u v (b : ℤ) (artin_galois_le_lem_2990 k b))).convex_measure_eq_lem_4092 (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [matrix_eq_lem_1274, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212, CoreArithmeticNs170.Sub.matrix_eq_lem_10, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem,
      ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_iff_lem_2, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := val_fld_2980 _ fun v => by
        have hs := CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (h_le_hyp_9800 v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (val_fld_588 v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [AnalyticZeroFree.Field.ArtinGaloisNs1730.galois_card_lt_lem, hG (2 * b) hu2, hG b hu]
  apply CoreArithmeticNs170.Sub.ext
  intro x
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, ConvexMeasureNs2026.MatrixLinearNs254.matrix_linear_iff_lem_2]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756
