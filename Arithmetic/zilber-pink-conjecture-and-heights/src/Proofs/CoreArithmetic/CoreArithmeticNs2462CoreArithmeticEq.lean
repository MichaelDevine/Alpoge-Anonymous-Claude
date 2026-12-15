module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462AbsLe1022

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2462

open scoped BigOperators

variable {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace CoreArithmeticNs3624

theorem core_arithmetic_eq_lem_3578 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) : max (a' e al absDef_232 ω n 0 - mvpolyPolyDef_720 e) 0 = coreArithmeticDef_942 e al absDef_232 ω n 0 := by
  have hq := core_arithmetic_le_lem_6676 h 0
  have hw := h.prop_fld_2124 0
  have he := h.tot_deg_le_lem_36
  have hg := le_max_right (artinGaloisDef_1432 al absDef_232) 0
  have val_fld_2864 : T e al absDef_232 ω 0 = min ((1 - max (artinGaloisDef_1432 al absDef_232) 0) / 2) (ω 0 + 1 - mvpolyPolyDef_720 e) := by
    rw [← abs_le_lem_1022]
    rfl
  unfold coreArithmeticDef_942 p tau_2 mvpoly_poly_eq_lem_126 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  rw [if_pos rfl, val_fld_2864]
  unfold a' mvpolyPolyDef_720
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al absDef_232 ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (artinGaloisDef_1432 al absDef_232) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (artinGaloisDef_1432 al absDef_232) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (artinGaloisDef_1432 al absDef_232) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (artinGaloisDef_1432 al absDef_232) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (artinGaloisDef_1432 al absDef_232) 0 + ω 0) / 2 - e)]
    ring

theorem core_arithmetic_lt_lem_614 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hb : coreArithmeticDef_1234 e ω i < mvpoly_poly_eq_lem_126 e al absDef_232 ω i) :
    0 < artinGaloisDef_1432 al absDef_232 ∧ T e al absDef_232 ω i = 1 - al + absDef_232 := by
  have hY : 0 ≤ coreArithmeticDef_1234 e ω i := le_max_right _ _
  have hX : 0 < (CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i + ω i) / 2 - e := by
    have h1 : 0 < mvpoly_poly_eq_lem_126 e al absDef_232 ω i := hY.trans_lt hb
    unfold mvpoly_poly_eq_lem_126 CoreArithmeticNs3406.convexMeasureDef_308 at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i + ω i := by linarith
  have he := h.polynomial_rings_lt_lem_40
  have hg : 0 < artinGaloisDef_1432 al absDef_232 := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.prop_fld_1300 j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.core_arithmetic_eq_zero_lem_84 _ (Nat.le_add_left i₀ j)).le)
        (h.prop_fld_2124 j)
    have hp : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i = 0 := by
      unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have h_eq_hyp_2502 : absDef_496 al absDef_232 = 1 - al + absDef_232 := by
    rw [abs_le_lem_1022, max_eq_left hg.le]
    unfold artinGaloisDef_1432
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - artinGaloisDef_1432 al absDef_232 / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82 at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82 at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.sum_eq_lem_88 (Nat.zero_le j)
      have := h.sum_eq_lem_88 (Nat.zero_le (j + 1))
      linarith
  have val_fld_2864 : T e al absDef_232 ω 0 = 1 - al + absDef_232 := by
    have h1 : absDef_496 al absDef_232 ≤ ω 0 + 1 - mvpolyPolyDef_720 e := by
      rw [h_eq_hyp_2502]
      unfold artinGaloisDef_1432 at h0
      unfold mvpolyPolyDef_720
      linarith
    simp only [T]
    rw [min_eq_left h1, h_eq_hyp_2502]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82 at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.sum_eq_lem_88 (show l ≤ j by omega)
    have := h.sum_eq_lem_88 (show l + 1 ≤ j + 1 by omega)
    linarith
  have core_arithmetic_eq_lem_7230 : ∀ l, l ≤ i → T e al absDef_232 ω l = 1 - al + absDef_232 := by
    intro l
    induction l with
    | zero => exact fun _ => val_fld_2864
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al absDef_232 ω l ≤ T e al absDef_232 ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + absDef_232 := by
        have := h.core_arithmetic_eq_lem_17296
        have := h.val_fld_5790
        linarith
      rw [core_arithmetic_le_lem_376 h l, min_eq_left h1, hc, max_eq_right h2]
  exact core_arithmetic_eq_lem_7230 i le_rfl

theorem core_arithmetic_eq_lem_132 (i : ℕ) :
    d e al absDef_232 ω n i = tau_2 e al absDef_232 ω i + 2 * ackermannBound e al absDef_232 ω i + (mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i) := by
  unfold d coreArithmeticDef_942 coreArithmeticDef_2510 p
  ring

theorem core_arithmetic_le_lem_476 {T κ τ Δ al absDef_232 g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - absDef_232 < T ∧ κ = T) ∨ (T ≤ al - absDef_232 ∧ κ = min T absDef_232))
    (h_le_hyp_10234 : 0 ≤ Δ) (h_le_hyp_14236 : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * absDef_232) 0)
    (hT : T ≤ 1 - al + absDef_232) (h_abs_eq_hyp_6 : 0 < Δ → T = 1 - al + absDef_232) (hd : τ + 2 * κ + Δ ≤ 1) (matrix_linear_ne_zero_lem_686 : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * absDef_232) 0 = τ + Δ ∧
      (0 < τ → κ = absDef_232 ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have h_le_hyp_8702 : τ = 0 := by
      rw [hτ, hk]
      ring
    have h_ne_zero_hyp_186 : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have h_not_hyp_102 : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [h_le_hyp_8702]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T absDef_232 with h_prime_mem_hyp_6 | h_prime_mem_hyp_6
    · have hk' : κ = T := by rw [hk, min_eq_left h_prime_mem_hyp_6]
      have h_le_hyp_8702 : τ = 0 := by
        rw [hτ, hk']
        ring
      have h_le_hyp_10278 : τ + 2 * κ + Δ ≤ al := by
        rcases h_le_hyp_10234.lt_or_eq with hp | hz
        · have := h_abs_eq_hyp_6 hp
          linarith
        · rw [h_le_hyp_8702, hk', ← hz]
          linarith
      rw [min_eq_left h_le_hyp_10278]
      refine ⟨?_, fun ht => absurd ht (by rw [h_le_hyp_8702]; exact lt_irrefl 0)⟩
      rcases h_le_hyp_10234.lt_or_eq with hp | hz
      · have := h_abs_eq_hyp_6 hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = absDef_232 := by rw [hk, min_eq_right h_prime_mem_hyp_6.le]
      have h_le_hyp_10278 : τ + 2 * κ + Δ  ≤ al := by
        rcases h_le_hyp_10234.lt_or_eq with hp | hz
        · have h1 := h_abs_eq_hyp_6 hp
          have h2 : g = 2 * al      - 1 - 2 * absDef_232 := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left h_le_hyp_10278]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', h_le_hyp_10278⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem artin_galois_eq_lem_5124 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hd : d e al absDef_232 ω n i ≤ 1) :
    max (2 * min (d e al absDef_232 ω n i) al - d e al absDef_232 ω n i - 2 * absDef_232) 0 =
        tau_2 e al absDef_232 ω i + (mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i) ∧
      (0 < tau_2 e al absDef_232 ω i → ackermannBound e al absDef_232 ω i = absDef_232 ∧ d e al absDef_232 ω n i ≤ al) := by
  rw [core_arithmetic_eq_lem_132] at hd ⊢
  have hκ : (al - absDef_232 < T e al absDef_232 ω i ∧ ackermannBound e al absDef_232 ω i = T e al absDef_232 ω i) ∨
      (T e al absDef_232 ω i ≤ al - absDef_232 ∧ ackermannBound e al absDef_232 ω i = min (T e al absDef_232 ω i) absDef_232) := by
    unfold ackermannBound
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al absDef_232 ω i ≤ 1 - al + absDef_232 := by
    have := polynomial_rings_le_lem_1844 h i
    have := le_max_left (artinGaloisDef_1432 al absDef_232) 0
    unfold artinGaloisDef_1432 at *
    linarith
  exact core_arithmetic_le_lem_476 rfl hκ (sub_nonneg.mpr (core_arithmetic_le_lem_1596 h i).1) (core_arithmetic_le_lem_316 h i).1 rfl hT
    (fun hp => (core_arithmetic_lt_lem_614 h i (by linarith)).2) hd h.core_arithmetic_eq_lem_17296

end CoreArithmeticNs3624

end AnalyticZeroFree.CoreArithmeticNs2462
