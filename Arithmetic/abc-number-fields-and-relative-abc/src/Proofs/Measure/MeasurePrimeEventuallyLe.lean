module

public import Proofs.Measure.MeasureZmodPrime21
public import Proofs.Measure.MeasureZmodPrime41
import Proofs.Measure.MeasureZmodPrimeLe21

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs5947

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [W.IsDense]
theorem dist_log_le_of_nnreal_lem_4 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E')
    (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  dist_log_le_of_nnreal_lem_6 hx h hE h_step_42058 hτ h2

private theorem eventually_le_lem_26 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ x : ℝ,
    x ≤ c * s.t * s.aux_sym_5656 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.aux_sym_5656 b * s.lam := by
  filter_upwards [eventually_le_lem_54 c 1 (2 * b), eventually_lt_lem_7, eventually_le_lem_19 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.aux_sym_5656 b ^ 2 = s.aux_sym_5656 (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem eventually_dist_le_lem_23 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J)
    (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ B : Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j)), ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) ≤ 1) ∧
      (aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ s.aux_sym_5656 a * s.lam →
        AuxStruct242 T j (s.aux_sym_5656 a' * s.lam) (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [eventually_le_lem_65 h₀, eventually_lem_11 n C₀, eventually_le_lem_17 n h₀, eventually_lem_13, eventually_le_lem_26 40 (a' + 1), eventually_le_lem_54 3 0 a',
    eventually_le_lem_59 (a' + 1), eventually_le_lem_59 (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, aux_sym_3877, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have aux_sym_4185 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, aux_sym_403, aux_sym_3679, main⟩ := dist_le_lem_325 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [aux_sym_4185] at aux_sym_3679 main
  refine ⟨z, aux_sym_403, fun E hE => (aux_sym_3679 E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.aux_sym_5656 (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem eventually_dist_le_lem_18 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J)
    (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ (B : Box (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) (s.aux_decl_53 n C₀ 1)) (δ : ℝ) (yh), aux_sym_7899 T j δ yh →
    ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) → dist z (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.aux_sym_5656 a * s.lam → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ s.aux_sym_5656 a * s.lam →
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))) ≤ s.aux_sym_5656 a * s.lam →
        ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) → dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) (T.q j E) ≤ s.aux_sym_5656 a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [eventually_le_lem_65 h₀, eventually_lem_11 n C₀, eventually_le_lem_17 n h₀, eventually_lem_13, eventually_le_lem_26 320 b, eventually_le_lem_26 572 c, eventually_le_lem_54 17 0 a',
    eventually_le_lem_59 (2 * b + 1 + 1), eventually_lt_lem_7, aux_lem_1510 (2 * √(n + 1))] with
    s hp ok sz ⟨ht, aux_sym_3877, _⟩ root aux_sym_8209 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have aux_sym_4185 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, aux_sym_403, aux_sym_3679, main⟩ := dist_le_lem_163 (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, aux_sym_4185] at aux_sym_3679 main
  refine ⟨z, aux_sym_403, fun E₁ E₂ h₁ h₂ => (aux_sym_3679 E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.aux_sym_5656 (2 * b + 1 + 1) * s.lam with hx
  have aux_sym_797 : x ≤ s.aux_sym_5656 b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have aux_sym_3429 : s.aux_sym_5656 b * s.lam ≤ s.aux_sym_5656 c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have aux_sym_6810 : s.aux_sym_5656 b * s.lam ≤ s.lam * s.t := by
    have : s.aux_sym_5656 b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := aux_sym_8209 (22 * (s.aux_sym_5656 b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.aux_sym_5656 b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.aux_sym_5656 b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_step_37031 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_step_37031
  linarith

end aux_sym_4249.aux_sym_1256
