import Proofs.NumberField.NumberFieldMvpolyMatrixDefs6
import Proofs.General.AuxLeLemmas21
import Proofs.Finset.FinsetSum2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype AuxNs4304 AuxNs2315
open scoped Nat

namespace AuxNs4219

variable {G : ℕ → ℕ}

theorem aux_lem_20955 (h : aux_sym_8606 G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem aux_le_lem_10398 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (aux_sym_5952.1.aux_le_lem_5661 (aux_sym_5952.1.up (hm.trans (aux_sym_5952.1.aux_le_lem_152 b)) (by norm_num))).trans (aux_sym_5952.2 b)

theorem aux_le_lem_11 (h : aux_sym_8606 G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.aux_sym_582 i b)

theorem aux_lem_11 {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : auxDef_823 M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ aux_sym_5756 g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold auxDef_823 at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (aux_sym_5756 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (aux_sym_5756 g + T)) = Z at this hle
  omega

end AuxNs4219

open AuxNs4219 in
theorem aux_lem_5555 : AuxNs4219 := by
  intro h_step_36822 h_step_54226 aux_sym_2575 h_step_9551 h_step_20369 M₁ N h_step_8873 h_step_52494
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_step_8873 g n hg).1 (by unfold aux_sym_5756; positivity),
    fun M hM hd => (h_step_8873 g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' aux_sym_5952 => ?_⟩
  have h := aux_sym_5952.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := aux_lem_20955 h (by norm_num)
  have hF := h_step_36822 G G^[99] L₀
  have hS := h_step_20369 G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_step_8873 g n hg).1 (by unfold aux_sym_5756; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (h_step_8873 g n hg).1 (by unfold aux_sym_5756; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D h_step_33768
    obtain ⟨-, h₄, aux_sym_8119, -⟩ := aux_lem_11 (h_step_8873 g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [matrixComplexProdDef]⟩, ?_⟩
      unfold numberFieldFinrankDef_41
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := h_step_54226 G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ aux_sym_8119 h₄ hk ((h_step_9551 g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.aux_sym_266 (h.aux_sym_351 (aux_le_lem_11 h (by omega) 3)
          (h.aux_sym_266 (aux_le_lem_11 h (by omega) 2) (aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 h (by norm_num) (by norm_num))))
          (h.aux_sym_351 (aux_sym_5167.AuxNs2305.AuxNs6858.aux_le_lem_6237 h (by norm_num) (by norm_num)) (aux_le_lem_11 h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.aux_sym_3857 le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.aux_sym_266 (h.up (h.aux_sym_266 (aux_le_lem_11 h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.aux_le_lem_9759 (99 * 99) k₃).trans (aux_le_lem_10398 aux_sym_5952 (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, aux_sym_8119, hN⟩ := aux_lem_11 (h_step_8873 g n hg).1 hM hd
    have h_step_37040 := h_step_52494 g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have h_step_37774 : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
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
    obtain ⟨aux_sym_8036, aux_sym_8976⟩ := aux_sym_2575 G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (matrixComplexDef_119 M) aux_sym_8119 h₄ (by omega) (h_step_9551 g M hM h₄).1 (hS g M hM).1 n _ h_step_37040 h_step_37774 τ hτ
    intro D
    refine ⟨aux_sym_8036, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((aux_sym_8976 L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.aux_le_lem_2123 _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.aux_sym_3857 le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.aux_sym_266 (h.aux_sym_266 (h.aux_sym_266 (aux_le_lem_11 h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (aux_le_lem_11 h (by omega) 101)
    exact_mod_cast (h.aux_le_lem_9759 (99 * 99) k₃).trans (aux_le_lem_10398 aux_sym_5952 (by norm_num) _)

end aux_sym_5167.aux_sym_6953.AuxNs6656
