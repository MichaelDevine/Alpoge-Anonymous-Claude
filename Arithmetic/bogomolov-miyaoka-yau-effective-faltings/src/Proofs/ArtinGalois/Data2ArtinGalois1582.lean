import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2WittSubspaceLe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val NumberField
open scoped Classical NNReal

theorem artin_galois_prop_lem_1582 (hp : WittSubspaceNs2.WittSubspaceNs188) {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame ArtinGaloisStruct462 K} {b : Fin s → ArtinGaloisStruct462} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → ArtinGaloisStruct462}
    {ε ε' A A' : ℝ} (h : IsMatrixLinearExistsPred40 g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    IsMatrixLinearExistsPred40 g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l h_step_hyp_29334 hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (log_height_le_lem_88 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (IsConvexMeasureExistsPred82 E T c q hh y l h_step_hyp_29334 hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem artin_galois_eq_lem_10492 : IsArtinGaloisEqPred944 := by
  intro hp h_step_hyp_41694 h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, h_eq_hyp_1652, A, hA⟩ := h2 g n hg
  obtain ⟨MatrixLinearNs2194, h_le_hyp_15240, h_step_hyp_34548⟩ := h_step_hyp_41694 g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + MatrixLinearNs2194 * max A₀ 0 + 1, h0, h1, h_eq_hyp_1652,
    fun m s n' p ε => MatrixLinearNs2194 + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C h_step_hyp_21130
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C h_step_hyp_21130
  have h_ne_zero_hyp_280 : 0 ≤ C.H + 1 := by have := log_height_le_lem_88 hp (fun m : C.G.support => C.G.coeff m); unfold Plane.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + MatrixLinearNs2194 * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg h_le_hyp_15240 hB; linarith
  have hV : V ≤ MatrixLinearNs2194 * (ht b + 1) := h_step_hyp_34548 K X s b V hS.branch ((artin_galois_le_lem_2206 hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_ne_zero_hyp_280)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, prop_fld_1538, h_step_hyp_8770, h_le_hyp_8008⟩ := hS.sum_ne_zero_of_abs_lem
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.schemes_curves_eq_lem_248, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA h_ne_zero_hyp_280),
    ⟨M, prop_fld_1538, h_step_hyp_8770.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA h_ne_zero_hyp_280) hF), h_le_hyp_8008⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + MatrixLinearNs2194 * max A₀ 0 + 1) * (C.H + 1) + (MatrixLinearNs2194 + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb h_le_hyp_15240
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) h_ne_zero_hyp_280
    have matrix_linear_eq_lem_9940 := mul_nonneg hB h_ne_zero_hyp_280
    nlinarith
  exact artin_galois_prop_lem_1582 hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end Arithmetic2.Parshin.Data2
