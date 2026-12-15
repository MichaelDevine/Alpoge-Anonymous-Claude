import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522ExpLe586

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open CoreArithmeticNs2522 CoreArithmeticNs1168.K Matrix Complex Arithmetic2.V.EffectiveForm

def combinatoricsGraphDef_396 (g : ℕ) : ℕ := 2 * CoreArithmeticNs2522.coreArithmeticDef_1530 g + 64 * g ^ 3

namespace CombinatoricsGraphNs1098

variable {g : ℕ}

def convex_measure_eventually_lem_2 {N : ℕ} (b : CoreArithmeticNs3768 g N) : MatrixStruct28 g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem combinatorics_graph_eq_of_matrix_lem_26 {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : CoreArithmeticNs3768 g N) : matrixDef_900 s (2 * N) Ω z (convex_measure_eventually_lem_2 b).1 = matrixDef_900 s N Ω z b := by
  simp [matrixDef_900, convex_measure_eventually_lem_2, mul_div_mul_left]

theorem combinatorics_graph_eq_of_matrix_lem_138 (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    matrixMatrixDef_96 Ω s u = matrixDef_738 Ω (artinGaloisDef_132 s) u := by
  rw [matrixMatrixDef_96, matrixDef_738, ex]
  congr 1
  have e : artinGaloisDef_132 u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem combinatorics_graph_eq_of_matrix_lem_46 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) N) (j : Fin g) :
    matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) (fun x => (x j : ℂ)) = ex (-(artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2)) * matrixDef_900 {j} N Ω 0 b := by
  rw [matrixMatrixDef_18, matrixSumMatrixDef_6, matrixDef_900, matrixSumMatrixDef_30]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (IsConvexMeasureExistsPred2 b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [IsConvexMeasureExistsPred2, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2 := by
    funext i
    simp [IsConvexMeasureExistsPred2, artinGaloisDef_132]
  rw [hu, hz, combinatorics_graph_eq_of_matrix_lem_138]
  congr 1
  simp [matrixDef_272]

theorem norm_eq_lem_410 (a b : Fin g → ℝ) : ‖ex (-(artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 b))‖ = 1 := by
  have : artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, artinGaloisDef_132]
  rw [this, ex, Complex.norm_exp]
  simp

theorem det_exp_le_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : CombinatoricsGraphNs10 Ω) (hN : CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ N) :
    ∃ I : Fin g → MatrixLinearNs1568 (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * CoreArithmeticNs2522.matrixSumMatrixDef_2 Ω)) ≤
        ‖(of fun k j => matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [CoreArithmeticNs2522.coreArithmeticDef_1530, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have core_arithmetic_eq_lem_15176 : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, ConvexMeasureNs1542 fun x : Fin g → ℝ => (x j : ℂ) := fun j => abs_sum_le_lem_190 (some j)
  choose c hc hc' using fun k => matrix_norm_sum_le_lem_4 (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (MatrixLinearNs1568 (Fin g) N) (Fin g) ℂ := of fun b j => matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → MatrixLinearNs1568 (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => matrixMatrixDef_96 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => matrix_linear_ne_zero_lem_362 _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := det_card_le_of_matrix_lem_24 (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (core_arithmetic_eq_lem_15176 k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.exp_norm_le_of_abs_lem_8 hN (core_arithmetic_eq_lem_15176 k) (hp j) 0
      rw [← hc' k Ω _ _ h.InjSurjStruct (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := exp_le_lem_586 hN
    have h_ne_zero_hyp_1574 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ h_ne_zero_hyp_1574]
      nlinarith [mul_le_mul_of_nonneg_right f₄ h_ne_zero_hyp_1574.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * CoreArithmeticNs2522.matrixSumMatrixDef_2 Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, exp_norm_eq_lem_10, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.combinatorics_graph_le_of_abs_lem_34 (core_arithmetic_eq_lem_15176 k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := det_norm_le_of_matrix_lem_4 (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem det_norm_eq_of_matrix_lem_10 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → MatrixLinearNs1568 (Fin g) N) :
    ‖(of fun k j => matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 (I k)) fun x => (x j : ℂ)).det‖ = ‖matrixDetMatrixDef_14 N Ω I‖ := by
  have e : (of fun k j => matrixMatrixDef_18 Ω (IsConvexMeasureExistsPred2 (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(artinGaloisDef_132 (IsConvexMeasureExistsPred2 (I k)).1 ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 (I k)).2)) * (of fun k j => matrixDef_900 {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, combinatorics_graph_eq_of_matrix_lem_46]
  rw [e, det_mul_column, norm_mul, norm_prod, matrixDetMatrixDef_14]
  simp [norm_eq_lem_410]

end CombinatoricsGraphNs1098

theorem combinatorics_graph_le_lem_422 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g : ℕ) : combinatoricsGraphDef_396 g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.core_arithmetic_le_lem_262 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have h_le_hyp_118 : 64 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have a₁ : g + 4 ≤ G^[3] g := h.log_le_lem_14 h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.core_arithmetic_le_lem_770 a₁
  have b₁ : g + 2 ≤ G^[3] g := h.log_le_lem_14 h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.core_arithmetic_le_lem_62 b₁
  have c₁ : CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ G^[5] g := h.tensor_liouville_le_lem_8 a₂ b₂
  have c₂ : 2 * CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ G^[6] g := h.tensor_liouville_le_lem_8 (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.artin_galois_le_of_nat_deg_lem h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.tensor_liouville_le_lem_8 (h.up h_le_hyp_118 (by norm_num)) d₁
  have e₁ : combinatoricsGraphDef_396 g ≤ G^[7] g := h.log_le_lem_14 c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open CombinatoricsGraphNs1098 in
theorem combinatorics_graph_dvd_lem_14 : CombinatoricsGraphNs1098 combinatoricsGraphDef_396 := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ N := by
    have : 2 * CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < CoreArithmeticNs2522.coreArithmeticDef_1530 g := by unfold CoreArithmeticNs2522.coreArithmeticDef_1530; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω h_step_hyp_61992 => ?_⟩
  obtain ⟨I, hI⟩ := det_exp_le_of_matrix_lem h_step_hyp_61992 hN
  refine ⟨fun k => convex_measure_eventually_lem_2 (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ CoreArithmeticNs2522.matrixSumMatrixDef_2 Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (h_step_hyp_61992.core_arithmetic_ne_zero_lem_442 i)
    have hl : (64 : ℝ) * g ^ 3 ≤ combinatoricsGraphDef_396 g := by
      unfold combinatoricsGraphDef_396
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (CoreArithmeticNs2522.coreArithmeticDef_1530 g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (combinatoricsGraphDef_396 g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [det_norm_eq_of_matrix_lem_10]
    simp only [matrixDef_550, matrixDetMatrixDef_14, Function.comp_apply, combinatorics_graph_eq_of_matrix_lem_26]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
