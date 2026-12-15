module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart25

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem matrix_linear_eq_lem_12862 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h coeff_ne_zero_of_val_lem
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem matrix_linear_eq_lem_3714 (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      matrix_linear_eq_lem_12862]
  simp only [smul_eq_C_mul]; ring

theorem matrix_linear_dvd_lem_68 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      matrix_linear_eq_lem_3714]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def prodDef_114 (D : Data2 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem prod_mem_lem_290 (D : Data2 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    prodDef_114 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem deg_lt_lem_14 (D : Data2 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (prodDef_114 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [prod_mem_lem_290]
  set P := ∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0
  refine deg_nat_deg_abs_le_lem fun coeff_ne_zero_of_val_lem => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => matrix_nat_deg_le_lem_2 _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have h_eq_hyp_32 : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem matrix_linear_le_lem_2102 (j e : ℕ) :
    (D.polynomialRingsDef_1168 e).map (matrixCoeffDef_4 (prodDef_114 D v₀ j) e (e + j * (k - 2))) ≤ D.polynomialRingsDef_1168 (e + j * (k - 2)) := by
  rw [core_arithmetic_eq_lem_13742, core_arithmetic_eq_lem_13742]
  refine le_iInf fun v => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (iInf_le _ v)).trans ?_
  refine matrix_linear_le_of_matrix_det_lem_34 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := deg_lt_lem_14 D hk v₀ j (matrix_det_deg_exists_lem (D.g v) hi)
  by_cases core_arithmetic_eq_lem_15176 : v = v₀
  · subst core_arithmetic_eq_lem_15176
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : matrixMatrixDef_274 (D.g v) 0 = C (D.g v 0 1) := by simp [matrixMatrixDef_274, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * prodDef_114 D v j (matrix_linear_eq_of_mvpoly_poly_lem (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (matrix_linear_eq_of_mvpoly_poly_lem (D.g v) e i).degree < (e - i : ℕ) :=
        deg_lt_of_nat_deg_lem (by rw [hl, ← C_pow, natDegree_C]) (deg_lt_of_matrix_lem_2 (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using deg_lt_lem_14 D hk v j hb
    · show _ = matrixMatrixDef_274 (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.IsMatrixLePred24 core_arithmetic_eq_lem_15176 (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : matrixMatrixDef_274 (D.g v) 0 ^ i ∣ matrixMatrixDef_274 (D.g v) 0 ^ j * hasseDeriv j (matrix_linear_eq_of_mvpoly_poly_lem (D.g v) e i) :=
      matrix_linear_dvd_lem_68 _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, matrixMatrixDef_274 (D.g u) 0
    have hP : prodDef_114 D v₀ j (matrix_linear_eq_of_mvpoly_poly_lem (D.g v) e i) = matrixMatrixDef_274 (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [prod_mem_lem_290, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, deg_nat_deg_abs_le_lem fun coeff_ne_zero_of_val_lem => ?_, hP⟩
    rw [hP] at hT
    have hl : matrixMatrixDef_274 (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [matrixMatrixDef_274] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl coeff_ne_zero_of_val_lem)).2 hT
    rw [natDegree_mul hl coeff_ne_zero_of_val_lem, natDegree_pow, matrixMatrixDef_274, natDegree_linear hα] at this
    simp only [id]; omega

theorem matrix_linear_eq_lem_7040 (hoff : D.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    D.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => (D.polynomialRingsDef_1168 (e + j * (k - 2))).map (matrixDef_770 (0, 1) _) := by
  intro x hx
  refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [matrixMatrixDef_274, Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := arithmeticAction M.W (matrixCoeffDef_4 (prodDef_114 D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, matrix_sum_iff_lem_12, matrixCoeffDef_4, prod_mem_lem_290, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (matrix_linear_le_lem_2102 D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [matrixDef_770, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [matrixDef_770, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem matrix_linear_le_of_matrix_lem_80 {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (sum_eq_of_has_deriv_lem fun j : Fin e => A j).map T ≤ sum_eq_of_has_deriv_lem fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun r => ?_
  have : (fun _ : Unit => arithmeticAction M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((matrix_linear_iff_lem_502 _ _).1 hx j))

theorem matrix_linear_le_of_matrix_det_lem_38 (D : Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => A j) :
    D.matrix_linear_le_lem_1634 e e' ≤ complex_analytic_mem_lem g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : matrixMatrixDef_274 g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [matrixMatrixDef_274, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (sum_eq_of_has_deriv_lem fun r : Fin e' => A r) ≤ complex_analytic_mem_lem g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', suppCoeffDef e' (matrixMatrixDef_274 g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, suppCoeffDef, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => matrix_linear_mem_of_matrix_det_lem_6 hg A
        (fun s hs => hA hs ((matrix_linear_iff_lem_502 _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [Data2.matrix_linear_le_lem_1634]
  refine iSup_le fun i => ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h).trans (matrix_linear_le_of_matrix_lem_80 fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem matrix_linear_eq_of_matrix_det_lem_148 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (complex_analytic_mem_lem g A e).map (matrixMatrixDef_86 g q e) ≤ sum_eq_of_has_deriv_lem fun j : Fin q => A j := by
  rw [complex_analytic_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrixMatrixDef_86, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_ne_zero_of_matrix_lem_50 hg e).isUnit,
    Matrix.mul_one]
  exact matrix_linear_le_of_matrix_lem_80 fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem matrix_linear_ne_zero_lem_478 (D : Data2 M k) {β : ℝ} (h : D.IsArtinGaloisLtPred2 β ≠ 0) (n : ℕ) : D.IsArtinGaloisLtPred2 (β - n) = D.IsArtinGaloisLtPred2 β + n := by
  simp only [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem matrix_linear_eq_of_matrix_det_lem_102 (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.MatrixLinearNs2764 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤
      sum_eq_of_has_deriv_lem fun j : Fin q => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.MatrixLinearNs2764 (matrixMatrixDef_62 g) :=
    ⟨by simp [matrixMatrixDef_62, h₁, hc], fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_62, h₁, hc] using hoff.2 v⟩
  have core_arithmetic_eq_lem_1694 : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) core_arithmetic_eq_lem_1694) β)
  have hE : D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 β) ≤
      sum_eq_of_has_deriv_lem fun j : Fin (D.IsArtinGaloisLtPred2 β) => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (matrix_linear_eq_lem_7040 D hk h₀ hoff _).trans (convex_measure_le_lem_480 fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
    change _ = (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 _)).convex_measure_eq_lem_120 (0, 1)
    rw [D.matrix_le_lem_62 _ hoff, matrix_linear_ne_zero_lem_478 D (by have := j.2; omega)]
  rw [show D.matrixLinearDef_38.step β = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 β) from rfl, ← D.matrix_linear_eq_of_matrix_det_lem_86 hg hz _ q q le_rfl]
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _
      (matrix_linear_le_of_matrix_det_lem_38 D hg h₁ hA (by omega) hE)).trans (matrix_linear_eq_of_matrix_det_lem_148 hg _ (by omega))

theorem matrix_linear_eq_of_matrix_det_lem_156 (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) (β : ℝ) (q : ℕ) : (D.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤
      sum_eq_of_has_deriv_lem fun j : Fin q => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, matrix_linear_eq_lem_8896, h_eq_hyp_6922, artin_galois_ne_zero_lem_828, h_eq_hyp_3380⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have diff_det_eq_of_matrix_lem_6 : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, matrix_linear_eq_lem_8896, h_eq_hyp_6922, artin_galois_ne_zero_lem_828, h_eq_hyp_3380] at h
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_62]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6.isUnit, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6.isUnit⟩
  let D' : Data2 M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, diff_det_eq_of_matrix_lem_6]
    IsMatrixLePred24 := fun v w hvw h => D.IsMatrixLePred24 hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right diff_det_eq_of_matrix_lem_6
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have h_step_hyp_26934 : D'.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
    rw [convex_measure_eq_of_matrix_det_lem_16 D D' γ diff_det_eq_of_matrix_lem_6 (fun _ => rfl) rfl (0, 1)]
    simp [matrixMatrixDef_62, h_eq_hyp_6922, h_eq_hyp_3380]
  rw [← MatrixLinearNs1896.convex_measure_eq_of_matrix_lem_134 _ γ' g q, ← convex_measure_eq_lem_6746 D D' γ' (fun _ => rfl) rfl β, ← h_step_hyp_26934]
  refine matrix_linear_eq_of_matrix_det_lem_102 D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828]; ring
  · convert hoff.2 v using 1
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D', matrixMatrixDef_62, Matrix.mul_apply, Fin.sum_univ_two, h_eq_hyp_6922, h_eq_hyp_3380]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg diff_det_eq_of_matrix_lem_6
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h_eq_hyp_6922, h_eq_hyp_3380]; ring

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
