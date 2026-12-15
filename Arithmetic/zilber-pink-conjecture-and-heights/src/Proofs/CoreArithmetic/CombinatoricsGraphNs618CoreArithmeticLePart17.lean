module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem core_arithmetic_le_lem_5702 {c c' h_le_hyp_7594 : ℕ} {u T E matrix_linear_eq_lem_6312 ℓ : ℝ} (hu0 : 0 ≤ u) (h_step_hyp_4510 : u ≤ T) (hT : 4 ≤ T)
    (h_step_hyp_4904 : 0 ≤ E) (h_le_hyp_7238 : E ≤ T) (h_log_le_hyp_1102 : 0 ≤ matrix_linear_eq_lem_6312) (h_log_le_hyp_1182 : matrix_linear_eq_lem_6312 ≤ T) (h_step_hyp_7750 : 0 ≤ ℓ) (h_le_hyp_1288 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ h_le_hyp_7594 * E * u ^ c)) * matrix_linear_eq_lem_6312 + u ^ c' * (u ^ 2 * (T ^ h_le_hyp_7594 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ h_le_hyp_7594 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + h_le_hyp_7594 + c + 5) := by
  have val_fld_2864 : 0 < T := by linarith
  have h_step_hyp_48596 : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 h_step_hyp_4510 c'
  have matrix_eq_lem_588 : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 h_step_hyp_4510 c
  have matrix_linear_eq_zero_lem_508 : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 h_step_hyp_4510 2
  have h_le_hyp_15336 : 0 ≤ ℓ ^ c := pow_nonneg h_step_hyp_7750 c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ h_le_hyp_7594 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ h_le_hyp_7594 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ h_le_hyp_7594 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + h_le_hyp_7594 + c + 4) := by ring
    _ ≤ T * T ^ (c' + h_le_hyp_7594 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos val_fld_2864 _).le
    _ = T ^ (c' + h_le_hyp_7594 + c + 5) := by ring

theorem core_arithmetic_le_lem_1678 {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (h_step_hyp_4904 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem core_arithmetic_le_lem_1646 {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (h_step_hyp_4904 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem core_arithmetic_le_lem_1836 {B W M : ℕ} {T u q Y X : ℝ} (val_fld_5822 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (h_step_hyp_10942 : T ^ (B + W) = u ^ M) (h_step_hyp_61424 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX h_step_hyp_61424 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, h_step_hyp_10942]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem core_arithmetic_le_lem_170 {B W M k n : ℕ} {T u q Y X : ℝ} (val_fld_5822 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (polynomial_rings_eq_lem_774 : 1 ≤ q) (h_mem_hyp_2608 : 0 ≤ Y) (hY : Y ≤ T ^ B) (h_step_hyp_10942 : T ^ (B + W) = u ^ M) (h_step_hyp_61424 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have h_le_hyp_11368 : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ h_mem_hyp_2608 hY n).trans (pow_le_pow_right₀ (one_le_pow₀ val_fld_5822) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul h_le_hyp_11368 hX h_step_hyp_61424 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, h_step_hyp_10942]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ polynomial_rings_eq_lem_774 hk

theorem core_arithmetic_eq_of_log_lem_6 (ω : ConvexMeasureNs10) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.ConvexMeasureNs78 lo Y) (hn : 1 ≤ n)
    (h_le_hyp_15186 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (he : 0 < e) (h_ideal_eq_hyp_18 : e ≤ 1 / T) (hτ : 0 < τ)
    (h_step_hyp_1286 : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : CoreArithmeticNs3364, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, h_le_hyp_15186, hT, h_step_hyp_47444, he, h_ideal_eq_hyp_18, hτ, h_step_hyp_1286, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AnalyticZeroFree
