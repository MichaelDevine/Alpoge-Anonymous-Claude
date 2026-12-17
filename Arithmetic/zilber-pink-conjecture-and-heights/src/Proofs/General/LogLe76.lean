module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem aux_le_lem_8972 {c c' h_step_27130 : ℕ} {u T E aux_sym_5119 ℓ : ℝ} (hu0 : 0 ≤ u) (h_step_3958 : u ≤ T) (hT : 4 ≤ T)
    (h_step_4308 : 0 ≤ E) (h_step_25955 : E ≤ T) (h_step_50462 : 0 ≤ aux_sym_5119) (h_step_53870 : aux_sym_5119 ≤ T) (h_step_6812 : 0 ≤ ℓ) (h_step_4710 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ h_step_27130 * E * u ^ c)) * aux_sym_5119 + u ^ c' * (u ^ 2 * (T ^ h_step_27130 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ h_step_27130 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + h_step_27130 + c + 5) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_43007 : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 h_step_3958 c'
  have aux_sym_2239 : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 h_step_3958 c
  have aux_sym_3668 : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 h_step_3958 2
  have h_step_55718 : 0 ≤ ℓ ^ c := pow_nonneg h_step_6812 c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ h_step_27130 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ h_step_27130 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ h_step_27130 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + h_step_27130 + c + 4) := by ring
    _ ≤ T * T ^ (c' + h_step_27130 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos aux_sym_4786 _).le
    _ = T ^ (c' + h_step_27130 + c + 5) := by ring

theorem aux_le_lem_2447 {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (h_step_4308 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem aux_le_lem_2398 {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (h_step_4308 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem aux_le_lem_2751 {B W M : ℕ} {T u q Y X : ℝ} (aux_sym_9572 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (h_step_9608 : T ^ (B + W) = u ^ M) (h_step_54353 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX h_step_54353 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, h_step_9608]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem aux_le_lem_196 {B W M k n : ℕ} {T u q Y X : ℝ} (aux_sym_9572 : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (aux_sym_1386 : 1 ≤ q) (h_step_33655 : 0 ≤ Y) (hY : Y ≤ T ^ B) (h_step_9608 : T ^ (B + W) = u ^ M) (h_step_54353 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have h_step_40752 : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ h_step_33655 hY n).trans (pow_le_pow_right₀ (one_le_pow₀ aux_sym_9572) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul h_step_40752 hX h_step_54353 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, h_step_9608]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ aux_sym_1386 hk

theorem eq_of_log_lem_5 (ω : AuxNs26) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.AuxNs381 lo Y) (hn : 1 ≤ n)
    (h_step_55190 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (he : 0 < e) (h_step_14050 : e ≤ 1 / T) (hτ : 0 < τ)
    (h_step_1097 : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : AuxStruct286, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, h_step_55190, hT, h_step_41943, he, h_step_14050, hτ, h_step_1097, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end aux_sym_9833
