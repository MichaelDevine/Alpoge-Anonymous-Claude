module

public import Proofs.Measure.MeasureZmodPrime191
public import Proofs.Measure.MeasureZmodPrime166
import Proofs.Measure.MeasureZmodPrimeLe80

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (aux_sym_5656)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (eventually_le_lem_54 eventually_lt_lem_7 eventually_le_lem_59 eventually_lem_13)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs5947

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [W.IsDense]
theorem dist_log_le_of_nnreal_lem_4 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E')
    (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  dist_log_le_of_nnreal_lem_6 hx h hE h_step_42058 hτ h2

private theorem eventually_le_lem_26 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ x : ℝ,
    x ≤ c * s.t * s.aux_sym_5656 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.aux_sym_5656 b * s.lam := by
  filter_upwards [eventually_le_lem_54 c 1 (2 * b), eventually_lem_13] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.aux_sym_5656 b ^ 2 = s.aux_sym_5656 (2 * b) := by rw [Sc.aux_sym_5656, Sc.aux_sym_5656, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.aux_sym_5656; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem eventually_dist_le_lem_23 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ B : Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j)), ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) ≤ 1) ∧
      (aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ s.aux_sym_5656 a * s.lam →
        AuxStruct242 T j (s.aux_sym_5656 a' * s.lam) (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [eventually_lem_11 n C₀, eventually_le_lem_17 n h₀, eventually_le_lem_65 h₀, eventually_lem_13, eventually_le_lem_26 6656 a', eventually_le_lem_59 a',
    eventually_le_lem_59 (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have aux_sym_7933 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have aux_sym_5336 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, aux_sym_403, aux_sym_3679, sh⟩ :=
    dist_le_lem_325 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [aux_sym_5336] at aux_sym_3679 sh
  refine ⟨z, aux_sym_403, fun E hE => (aux_sym_3679 E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.aux_sym_5656 (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg aux_sym_7933.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem eventually_dist_le_lem_18 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (p : aux_sym_4191 C₀ s.J) (W : zmodPrimeDef_17 p.1) [W.IsDense] (T : AuxStruct14 W n s.lam s.aux_sym_36) (j : ℕ), j < n →
    ∀ (B : Box (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) (s.aux_decl_53 n C₀ 1)) (δ : ℝ) (yh), aux_sym_7899 T j δ yh →
    ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
      (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) →
        dist z (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.aux_sym_5656 a * s.lam → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ s.aux_sym_5656 a * s.lam →
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))) ≤ s.aux_sym_5656 a * s.lam →
        ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) →
          dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) (T.q j E) ≤ s.aux_sym_5656 a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [eventually_lem_11 n C₀, eventually_le_lem_17 n h₀, eventually_le_lem_65 h₀, eventually_lem_13, eventually_lt_lem_7, eventually_le_lem_54 32 0 a',
    eventually_le_lem_59 (a' + 1), eventually_le_lem_59 (2 * b + 1 + 1), eventually_le_lem_26 320 b,
    eventually_le_lem_26 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have aux_sym_7933 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, aux_sym_403, aux_sym_3679, last⟩ :=
    dist_le_lem_163 (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at aux_sym_3679 last h32
  refine ⟨z, aux_sym_403, fun E₁ E₂ h₁ h₂ => (aux_sym_3679 E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) aux_sym_7933.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) aux_sym_7933.le
  have h_step_48844 := mul_le_mul_of_nonneg_right h32 aux_sym_7933.le
  have aux_sym_4746 := mul_nonneg (pos b).le aux_sym_7933.le
  have aux_sym_5986 : s.aux_sym_5656 b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.aux_sym_5656]; linarith)) aux_sym_7933.le
  rw [← hb] at hq
  set h_step_21169 := s.aux_sym_5656 (2 * b + 1 + 1)
  set e := 4 * (h_step_21169 * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show h_step_21169 * s.lam + 3 * e ≤ 16 * (h_step_21169 * s.lam) by linarith)
    (mul_nonneg aux_sym_7933.le t0)
  have r := hr (20 * s.lam * s.t * (h_step_21169 * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.aux_sym_5656 b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg aux_sym_7933.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.aux_sym_5656 b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.aux_sym_5656 b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg aux_sym_4746 S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg aux_sym_4746 (sub_nonneg.2 aux_sym_5986)])
  linarith

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
