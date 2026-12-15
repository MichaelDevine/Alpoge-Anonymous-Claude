import Proofs.AbelianHeights.MatrixLinearNs2836VectorMatrixLinearNs2306
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.ConvexMeasureNs2232CombinatoricsGraphLe

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype CoreArithmeticNs2522 CombinatoricsGraphNs334
open scoped Nat

namespace AbelianHeightsNs344

variable {G : ℕ → ℕ}

theorem abelian_heights_le_lem_734 (h : CoreArithmeticNs3170 G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem abelian_heights_le_lem_1150 {G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_3712 (matrix_eq_zero_lem_168.1.up (hm.trans (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_134 b)) (by norm_num))).trans (matrix_eq_zero_lem_168.2 b)

theorem abelian_heights_le_lem_4 (h : CoreArithmeticNs3170 G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.core_arithmetic_le_lem_262 i b)

theorem prime_exists_lem {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : abelianHeightsDef_54 M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ coreArithmeticDef_1530 g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold abelianHeightsDef_54 at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (coreArithmeticDef_1530 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (coreArithmeticDef_1530 g + T)) = Z at this hle
  omega

end AbelianHeightsNs344

open AbelianHeightsNs344 in
theorem abelian_heights_eq_lem_518 : AbelianHeightsNs344 := by
  intro h_mem_hyp_2840 h_step_hyp_61286 prop_fld_480 h_step_hyp_10878 h_le_hyp_5670 M₁ N h_step_hyp_10084 h_eq_hyp_9156
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_step_hyp_10084 g n hg).1 (by unfold coreArithmeticDef_1530; positivity),
    fun M hM hd => (h_step_hyp_10084 g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' matrix_eq_zero_lem_168 => ?_⟩
  have h := matrix_eq_zero_lem_168.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := abelian_heights_le_lem_734 h (by norm_num)
  have hF := h_mem_hyp_2840 G G^[99] L₀
  have hS := h_le_hyp_5670 G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_step_hyp_10084 g n hg).1 (by unfold coreArithmeticDef_1530; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (h_step_hyp_10084 g n hg).1 (by unfold coreArithmeticDef_1530; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D h_eq_hyp_5872
    obtain ⟨-, h₄, polynomial_rings_eq_lem_5442, -⟩ := prime_exists_lem (h_step_hyp_10084 g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [matrixDef_238]⟩, ?_⟩
      unfold abelianHeightsDef_280
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := h_step_hyp_61286 G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ polynomial_rings_eq_lem_5442 h₄ hk ((h_step_hyp_10878 g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.log_le_lem_14 (h.tensor_liouville_le_lem_8 (abelian_heights_le_lem_4 h (by omega) 3)
          (h.log_le_lem_14 (abelian_heights_le_lem_4 h (by omega) 2) (Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 h (by norm_num) (by norm_num))))
          (h.tensor_liouville_le_lem_8 (Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232.sum_le_lem_896 h (by norm_num) (by norm_num)) (abelian_heights_le_lem_4 h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.core_arithmetic_le_lem_2330 le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.log_le_lem_14 (h.up (h.log_le_lem_14 (abelian_heights_le_lem_4 h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.core_arithmetic_le_lem_6198 (99 * 99) k₃).trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, polynomial_rings_eq_lem_5442, hN⟩ := prime_exists_lem (h_step_hyp_10084 g n hg).1 hM hd
    have h_eq_hyp_6426 := h_eq_hyp_9156 g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have h_step_hyp_42784 : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨coeff_ne_zero_of_val_lem, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := prop_fld_480 G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (matrixDef_550 M) polynomial_rings_eq_lem_5442 h₄ (by omega) (h_step_hyp_10878 g M hM h₄).1 (hS g M hM).1 n _ h_eq_hyp_6426 h_step_hyp_42784 τ hτ
    intro D
    refine ⟨coeff_ne_zero_of_val_lem, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((polynomial_rings_le_of_mvpoly_poly_lem_152 L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.witt_subspace_le_lem_236 _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.core_arithmetic_le_lem_2330 le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.log_le_lem_14 (h.log_le_lem_14 (h.log_le_lem_14 (abelian_heights_le_lem_4 h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (abelian_heights_le_lem_4 h (by omega) 101)
    exact_mod_cast (h.core_arithmetic_le_lem_6198 (99 * 99) k₃).trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) _)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
