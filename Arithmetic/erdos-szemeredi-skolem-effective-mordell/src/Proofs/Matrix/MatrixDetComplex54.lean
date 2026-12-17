import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.Matrix.MatrixDetComplexLe9

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs4304 AuxNs2092.K Matrix Complex aux_sym_5167.V.aux_sym_7037

def auxDef_7623 (g : ℕ) : ℕ := 2 * AuxNs4304.aux_sym_5756 g + 64 * g ^ 3

namespace AuxNs6866

variable {g : ℕ}

def aux_decl_394 {N : ℕ} (b : aux_sym_10374 g N) : auxDef_3815 g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem eq_of_matrix_complex_lem_67 {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : aux_sym_10374 g N) : matrixComplexMultisetDef_6 s (2 * N) Ω z (aux_decl_394 b).1 = matrixComplexMultisetDef_6 s N Ω z b := by
  simp [matrixComplexMultisetDef_6, aux_decl_394, mul_div_mul_left]

theorem eq_of_matrix_complex_lem_276 (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    matrixComplexDef_50 Ω s u = aux_sym_8395 Ω (aux_sym_822 s) u := by
  rw [matrixComplexDef_50, aux_sym_8395, ex]
  congr 1
  have e : aux_sym_822 u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem complex_eq_of_matrix_lem_41 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) N) (j : Fin g) :
    auxDef_249 Ω (aux_sym_283 b) (fun x => (x j : ℂ)) = ex (-(aux_sym_822 (aux_sym_283 b).1 ⬝ᵥ aux_sym_822 (aux_sym_283 b).2)) * matrixComplexMultisetDef_6 {j} N Ω 0 b := by
  rw [auxDef_249, matrixComplexSumDef_6, matrixComplexMultisetDef_6, matrixComplexMultisetDef_5]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (aux_sym_283 b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [aux_sym_283, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = aux_sym_822 (aux_sym_283 b).2 := by
    funext i
    simp [aux_sym_283, aux_sym_822]
  rw [hu, hz, eq_of_matrix_complex_lem_276]
  congr 1
  simp [auxDef_3497]

theorem norm_eq_lem_125 (a b : Fin g → ℝ) : ‖ex (-(aux_sym_822 a ⬝ᵥ aux_sym_822 b))‖ = 1 := by
  have : aux_sym_822 a ⬝ᵥ aux_sym_822 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, aux_sym_822]
  rw [this, ex, Complex.norm_exp]
  simp

theorem det_complex_le_of_matrix_lem_3 {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : AuxNs143 Ω) (hN : AuxNs4304.aux_sym_5756 g ≤ N) :
    ∃ I : Fin g → aux_sym_6119 (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * AuxNs4304.matrixComplexSumDef_3 Ω)) ≤
        ‖(of fun k j => auxDef_249 Ω (aux_sym_283 (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [AuxNs4304.aux_sym_5756, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have aux_sym_6589 : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, AuxNs4801 fun x : Fin g → ℝ => (x j : ℂ) := fun j => complex_of_option_lem_3 (some j)
  choose c hc hc' using fun k => matrix_complex_le_lem_12 (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (aux_sym_6119 (Fin g) N) (Fin g) ℂ := of fun b j => auxDef_249 Ω (aux_sym_283 b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → aux_sym_6119 (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => matrixComplexDef_50 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => ne_zero_of_complex_lem_37 _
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
  have hB := det_norm_le_of_matrix_lem_9 (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (aux_sym_6589 k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.norm_exp_le_of_complex_lem_49 hN (aux_sym_6589 k) (hp j) 0
      rw [← hc' k Ω _ _ h.aux_sym_325 (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := exp_le_lem_304 hN
    have h_step_43032 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ h_step_43032]
      nlinarith [mul_le_mul_of_nonneg_right f₄ h_step_43032.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * AuxNs4304.matrixComplexSumDef_3 Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_exp_eq_lem_2, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.aux_le_lem_8914 (aux_sym_6589 k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := det_norm_le_of_matrix_lem_10 (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem det_complex_eq_of_matrix_lem_10 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → aux_sym_6119 (Fin g) N) :
    ‖(of fun k j => auxDef_249 Ω (aux_sym_283 (I k)) fun x => (x j : ℂ)).det‖ = ‖matrixDetComplexDef_47 N Ω I‖ := by
  have e : (of fun k j => auxDef_249 Ω (aux_sym_283 (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(aux_sym_822 (aux_sym_283 (I k)).1 ⬝ᵥ aux_sym_822 (aux_sym_283 (I k)).2)) * (of fun k j => matrixComplexMultisetDef_6 {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, complex_eq_of_matrix_lem_41]
  rw [e, det_mul_column, norm_mul, norm_prod, matrixDetComplexDef_47]
  simp [norm_eq_lem_125]

end AuxNs6866

theorem aux_le_lem_1420 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g : ℕ) : auxDef_7623 g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.aux_sym_582 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.aux_le_lem_4309 g)
  have h_step_504 : 64 ≤ G^[2] g := le_trans (by norm_num) (h.aux_le_lem_4309 g)
  have a₁ : g + 4 ≤ G^[3] g := h.aux_sym_266 h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.aux_sym_1341 a₁
  have b₁ : g + 2 ≤ G^[3] g := h.aux_sym_266 h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.aux_le_lem_55 b₁
  have c₁ : AuxNs4304.aux_sym_5756 g ≤ G^[5] g := h.aux_sym_351 a₂ b₂
  have c₂ : 2 * AuxNs4304.aux_sym_5756 g ≤ G^[6] g := h.aux_sym_351 (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.aux_sym_32 h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.aux_sym_351 (h.up h_step_504 (by norm_num)) d₁
  have e₁ : auxDef_7623 g ≤ G^[7] g := h.aux_sym_266 c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open AuxNs6866 in
theorem aux_lem_7731 : AuxNs6866 auxDef_7623 := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : AuxNs4304.aux_sym_5756 g ≤ N := by
    have : 2 * AuxNs4304.aux_sym_5756 g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < AuxNs4304.aux_sym_5756 g := by unfold AuxNs4304.aux_sym_5756; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω h_step_54887 => ?_⟩
  obtain ⟨I, hI⟩ := det_complex_le_of_matrix_lem_3 h_step_54887 hN
  refine ⟨fun k => aux_decl_394 (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ AuxNs4304.matrixComplexSumDef_3 Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (h_step_54887.aux_sym_6074 i)
    have hl : (64 : ℝ) * g ^ 3 ≤ auxDef_7623 g := by
      unfold auxDef_7623
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (AuxNs4304.aux_sym_5756 g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (auxDef_7623 g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [det_complex_eq_of_matrix_lem_10]
    simp only [matrixComplexDef_119, matrixDetComplexDef_47, Function.comp_apply, eq_of_matrix_complex_lem_67]

end aux_sym_5167.aux_sym_6953.AuxNs6656
