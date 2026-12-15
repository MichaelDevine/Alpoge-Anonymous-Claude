module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.MatrixLinear.MatrixLinearNs2048CoeffProdNe
public import Proofs.ArtinGalois.MatrixLinearNs2048CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearBlocksNs2BlocksCoeffEqNat
public import Proofs.ArtinGalois.ArtinGaloisNs728CoeffLe84
public import Proofs.ArtinGalois.FieldLogCardLe
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.CombinatoricsGraph.FieldAbsLe292

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

namespace MatrixLinearNs400

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem inj_prop_of_matrix_lem_10 {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem matrix_le_lem_108 : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, h_step_hyp_46074⟩ := abs_le_lem_292 h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (h_step_hyp_46074 _ _).trans ?_
  have h_step_hyp_61424 : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) h_step_hyp_61424)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem matrix_exists_lem_298 {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : IsAbsMatrixLePred t N) (hN : N ≤ N') :
    IsAbsMatrixLePred t N' := fun i j => (ht i j).trans hN

theorem log_le_lem_1424 {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ artin_galois_le_lem_2990 k b⌉₊ ∧
      Real.log (⌈A * K ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have h_eq_hyp_3408 : 1 ≤ K ^ artin_galois_le_lem_2990 k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ artin_galois_le_lem_2990 k b := by nlinarith
  have hc : A * K ^ artin_galois_le_lem_2990 k b ≤ (⌈A * K ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) < A * K ^ artin_galois_le_lem_2990 k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ artin_galois_le_lem_2990 k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h_step_hyp_48370 : ((artin_galois_le_lem_2990 k b : ℕ) : ℝ) = 2 * k * b := by simp [artin_galois_le_lem_2990]
  rw [h_step_hyp_48370] at h1
  have h_step_hyp_25724 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_eq_hyp_1922 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' h_step_hyp_25724
  nlinarith

theorem log_le_lem_818 {k b n1 polynomial_rings_not_lem_24 d : ℕ} (hn : n1 + 2 * polynomial_rings_not_lem_24 = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * coreArithmeticDef_2634 (n1 + 2 * polynomial_rings_not_lem_24) + 3 * ((n1 : ℝ) + 2 * (polynomial_rings_not_lem_24 : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_log_le_hyp_1200 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have h_diff_hyp_84 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (polynomial_rings_not_lem_24 : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with h_step_hyp_43226
  have hS : 0 ≤ S := add_nonneg hlk h_diff_hyp_84
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (n1 + 2 * polynomial_rings_not_lem_24) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold coreArithmeticDef_2634
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have h_eq_hyp_7502 : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170]
    exact mul_le_mul_of_nonneg_left h_log_le_hyp_1200 hS
  calc 3 * coreArithmeticDef_2634 (n1 + 2 * polynomial_rings_not_lem_24) + 3 * ((n1 : ℝ) + 2 * (polynomial_rings_not_lem_24 : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [h_step_hyp_43226]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem matrix_linear_eq_lem_216 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : CoreArithmeticNs170.Sub.map (c • t) X = CoreArithmeticNs170.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [PlacedTensorLiouville.convex_measure_eq_lem_5700, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [PlacedTensorLiouville.convex_measure_eq_lem_5700, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end MatrixLinearNs400

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_le_lem_462 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ArtinGaloisNs1830 k), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.ConvexMeasureNs104 (primeDef_2 h z b) → h.W.ConvexMeasureNs104 (primeDef_2 h u b) →
      matrixDef_2 h E u b - C * b * ((ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b ⊓ primeDef_2 h u b)) +
          (ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h u b) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b ⊓ primeDef_2 h u b))) - C * b * Real.log (2 * b) ≤
        matrixDef_2 h E z b := by
  classical
  obtain ⟨CoreArithmeticNs816, h_step_hyp_5396, hpp⟩ := matrix_coeff_le_lem (h := h) k H
  obtain ⟨Cb, h_step_hyp_9860, h_ne_zero_hyp_1932⟩ := ArtinGaloisNs728.artin_galois_le_lem_866 h k H
  obtain ⟨A, hA, hnorm⟩ := MatrixLinearNs400.matrix_le_lem_108 h
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, val_fld_1682⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * CoreArithmeticNs816 ^ artin_galois_le_lem_2990 k b⌉₊ ∧ Real.log (⌈A * CoreArithmeticNs816 ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log CoreArithmeticNs816,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg h_step_hyp_5396)),
      fun b hb => MatrixLinearNs400.log_le_lem_1424 hA h_step_hyp_5396 k b hb⟩
  obtain ⟨c2, norm_le_lem_26, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => MatrixLinearNs400.log_le_lem_1424 hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have coeff_ne_zero_of_val_lem : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨CoreArithmeticNs782, prop_fld_2190, hm⟩ : ∃ CoreArithmeticNs782 : ℝ, 0 ≤ CoreArithmeticNs782 ∧ ∀ b n1 polynomial_rings_not_lem_24 : ℕ, n1 + 2 * polynomial_rings_not_lem_24 = 6 * k * b → 1 ≤ b →
      3 * coreArithmeticDef_2634 (n1 + 2 * polynomial_rings_not_lem_24) + 3 * ((n1 : ℝ) + 2 * (polynomial_rings_not_lem_24 : ℝ)) * Real.log (Fintype.card h.D) ≤
        CoreArithmeticNs782 * b * Real.log (2 * b) := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 polynomial_rings_not_lem_24 hn hb => MatrixLinearNs400.log_le_lem_818 hn hd hb⟩
  refine ⟨c1 + c2 + 2 * CoreArithmeticNs782, by positivity, ?_⟩
  intro E h_log_le_hyp_294 h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, h_step_hyp_16638⟩ := hpp E h_log_le_hyp_294 h₀ b
  have hc : ((((primeZmodPrimeDef E).coeff 0 : 𝓞 L) : L) ^ artin_galois_le_lem_2990 k b) ≠ 0 := pow_ne_zero _ (MatrixLinearBlocksNs2.coeff_ne_zero_lem_16 E h₀)
  have h_step_hyp_15638 : Function.Injective (Matrix.mulVec (((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact MatrixLinearBlocksNs2.matrix_det_ne_zero_lem_2 E b
  have h_matrix_hyp_32 : (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) =
      ((((primeZmodPrimeDef E).coeff 0 : 𝓞 L) : L) ^ artin_galois_le_lem_2990 k b) • ((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
        (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
        (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) =
        ((((primeZmodPrimeDef E).coeff 0 : 𝓞 L) : L) ^ artin_galois_le_lem_2990 k b) • (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have h_inj_hyp_268 : Function.Injective (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply h_step_hyp_15638
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, h_matrix_hyp_32, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have h_inj_hyp_36 : Function.Injective (Matrix.mulVec (((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact matrix_inj_prop_lem (h := h) E h₀ b (matrix_inj_eq_lem_16 (h := h) E b hxy)
  have h_matrix_hyp_76 : (toF (ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) =
      (toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) * (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) L) := Matrix.map_mul
  have h_inj_hyp_16 := inj_prop_of_matrix_lem_14 h.ω (MatrixLinearNs400.inj_prop_of_matrix_lem_10 h_inj_hyp_268)
  have h_inj_hyp_214 := inj_prop_of_matrix_lem_14 h.ω
    (MatrixLinearNs400.inj_prop_of_matrix_lem_10 (t := ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b) (by rw [h_matrix_hyp_76]; exact h_inj_hyp_36))
  obtain ⟨hN1, h_log_hyp_282⟩ := val_fld_1682 b hb
  have h_mem_hyp_3704 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω Q)) ((⌈A * CoreArithmeticNs816 ^ artin_galois_le_lem_2990 k b⌉₊ : ℕ) : ℝ) :=
    MatrixLinearNs400.matrix_exists_lem_298 (hnorm Q (CoreArithmeticNs816 ^ artin_galois_le_lem_2990 k b) h_step_hyp_16638) (Nat.le_ceil _)
  have h_step_hyp_2400 : ∀ i j, NumberField.house (((ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have h_abs_hyp_36 : ∀ m, NumberField.house (((ArtinGaloisStruct2 E b i m : 𝓞 L) : L) * ((matrix_det_ne_zero_of_lin_indep_lem_4 E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ artin_galois_le_lem_2990 k b * Cb ^ artin_galois_le_lem_2990 k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (h_ne_zero_hyp_1932 E h_log_le_hyp_294 b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (artin_galois_le_lem_1768 (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast h_log_le_hyp_294
      linarith
    refine (Finset.sum_le_sum fun m _ => h_abs_hyp_36 m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((artin_galois_le_lem_2990 k b : ℕ) : ℝ) ≤ 2 ^ artin_galois_le_lem_2990 k b := by exact_mod_cast (Nat.lt_two_pow_self (n := artin_galois_le_lem_2990 k b)).le
    have h_le_hyp_6528 : 0 ≤ Cb ^ artin_galois_le_lem_2990 k b := pow_nonneg (by linarith) _
    calc ((artin_galois_le_lem_2990 k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ artin_galois_le_lem_2990 k b * Cb ^ artin_galois_le_lem_2990 k b)
        ≤ 2 ^ artin_galois_le_lem_2990 k b * ((2 * (H : ℝ) + 1) ^ artin_galois_le_lem_2990 k b * Cb ^ artin_galois_le_lem_2990 k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) h_le_hyp_6528)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, h_log_eq_hyp_6⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 b hb
  have h_step_hyp_57334 : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_8 h.ω (ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b⌉₊ : ℕ) : ℝ) :=
    MatrixLinearNs400.matrix_exists_lem_298 (hnorm _ _ h_step_hyp_2400) (Nat.le_ceil _)
  have h_eq_hyp_8578 : h.W.ConvexMeasureNs104 (primeDef_2 h z b ⊓ primeDef_2 h u b) := CoreArithmeticNs170.ConvexMeasureNs104.inf hz hu
  have h_eq_hyp_8286 := matrix_linear_eq_of_matrix_lem_380 (h := h) E h₀ z b Q hc hQ
  have h_step_hyp_22216 := matrix_linear_eq_of_matrix_lem_380 (h := h) E h₀ u b Q hc hQ
  have h_det_hyp_70 : h.W.ConvexMeasureNs104 (polynomialRingsDef_682 h E u b) := by rw [← h_step_hyp_22216]; exact CoreArithmeticNs170.ConvexMeasureNs104.map _ hu
  have h_le_hyp_2852 : h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h z b ⊓ primeDef_2 h u b)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ h_eq_hyp_8578
  have h_sum_hyp_116 : CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h z b ⊓ primeDef_2 h u b) ≤ polynomialRingsDef_682 h E u b := by
    rw [← h_step_hyp_22216]; exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right
  have s1 := Ext.log_card_le_of_matrix_inj_lem_2 h.toExt hz h_eq_hyp_8578 inf_le_left Q h_inj_hyp_16 hN1 h_mem_hyp_3704
  have s2 := Ext.log_card_le_of_matrix_inj_lem_2 h.toExt h_det_hyp_70 h_le_hyp_2852 h_sum_hyp_116 (ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b) h_inj_hyp_214 hN2 h_step_hyp_57334
  have h_eq_hyp_322 : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      CoreArithmeticNs170.Sub.map ((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
        (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (CoreArithmeticNs170.Sub.map (toF Q) X).map (toF (ArtinGaloisStruct2 E b * matrix_det_ne_zero_of_lin_indep_lem_4 E b)) = X := by
    intro X hX
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_matrix_hyp_76, h_matrix_hyp_32, MatrixLinearNs400.matrix_linear_eq_lem_216 h hc]
    exact MatrixLinearBlocksNs2.matrix_linear_eq_of_matrix_det_lem_144 (MatrixLinearBlocksNs2.matrix_det_ne_zero_lem_2 E b) hX
  have h_step_hyp_27932 : CoreArithmeticNs170.Sub.map ((toF (ArtinGaloisStruct2 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) L) *
      (toF (polynomialRingsDef_2 E b) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L)) (primeDef_2 h z b ⊓ primeDef_2 h u b) ≤
        primeDef_2 h z b ⊓ primeDef_2 h u b :=
    le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (MatrixLinearBlocksNs2.matrix_le_lem_78 E z b))
      ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (MatrixLinearBlocksNs2.matrix_le_lem_78 E u b))
  rw [← h_step_hyp_22216, h_eq_hyp_322 _ (MatrixLinearBlocksNs2.matrix_le_lem_78 E u b), h_eq_hyp_322 _ h_step_hyp_27932] at s2
  have hmono := (ConvexMeasureNs826.tendsto_mono_exists_lem_2 (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have polynomial_rings_lt_lem_106 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b ⊓ primeDef_2 h u b) := sub_nonneg.2 (hmono inf_le_left)
  have matrix_linear_eq_lem_2406 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h u b) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b ⊓ primeDef_2 h u b) := sub_nonneg.2 (hmono inf_le_right)
  have h_eq_hyp_2272 := (ConvexMeasureNs826.tendsto_mono_exists_lem_2 (M := h.W.M) (ι := Fin (artin_galois_le_lem_2990 k b))).monotone
  have h_ideal_hyp_156 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h u b)) - ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h z b ⊓ primeDef_2 h u b)) :=
    sub_nonneg.2 (h_eq_hyp_2272 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right))
  have h_step_hyp_47456 : ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h u b)) - ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.map (toF Q) (primeDef_2 h z b ⊓ primeDef_2 h u b)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h u b) - ConvexMeasureNs826.matrixLinearDef_900 (primeDef_2 h z b ⊓ primeDef_2 h u b) := by
    have e1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) (primeDef_2 h u b)
    have e2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) (primeDef_2 h z b ⊓ primeDef_2 h u b)
    have matrix_linear_eq_lem_9940 := hmono (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF Q : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : primeDef_2 h z b ⊓ primeDef_2 h u b ≤ primeDef_2 h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (artin_galois_le_lem_2990 k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, artin_galois_le_lem_2990]; ring
  have hn2 : Fintype.card (Fin (artin_galois_le_lem_2990 k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, artin_galois_le_lem_2990]; ring
  have m1 := hm b _ _ hn1 hb
  have log_sum_prod_exists_lem := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have h_le_hyp_5980 : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ artin_galois_le_lem_2990 k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left h_log_hyp_282 polynomial_rings_lt_lem_106
  have p2 := mul_le_mul_of_nonneg_right h_step_hyp_47456 h_le_hyp_5980
  have core_arithmetic_ne_zero_lem_70 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 matrix_linear_eq_lem_2406
  have witt_subspace_eq_lem_336 := mul_nonneg (mul_nonneg hc1 polynomial_rings_eq_lem_496) matrix_linear_eq_lem_2406
  have core_arithmetic_exists_lem_182 := mul_nonneg (mul_nonneg norm_le_lem_26 polynomial_rings_eq_lem_496) polynomial_rings_lt_lem_106
  have matrix_linear_ne_zero_lem_334 := mul_nonneg (mul_nonneg prop_fld_2190 polynomial_rings_eq_lem_496) polynomial_rings_lt_lem_106
  have core_arithmetic_exists_lem_1208 := mul_nonneg (mul_nonneg prop_fld_2190 polynomial_rings_eq_lem_496) matrix_linear_eq_lem_2406
  have polynomial_rings_eq_lem_2634 := mul_nonneg (mul_nonneg hc1 polynomial_rings_eq_lem_496) hL
  have core_arithmetic_eq_lem_8902 := mul_nonneg (mul_nonneg norm_le_lem_26 polynomial_rings_eq_lem_496) hL
  unfold matrixDef_2
  rw [← h_eq_hyp_8286, ← h_step_hyp_22216]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
