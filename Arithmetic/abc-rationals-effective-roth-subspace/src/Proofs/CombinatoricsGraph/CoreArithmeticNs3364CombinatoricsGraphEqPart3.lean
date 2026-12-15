import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section SurjValStruct2
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem combinatorics_graph_eq_lem_3530 (top bot : B → σ) {c : B → ℤ}
    (Z : σ → convexMeasureDef_228) (hc : ∀ β, c β = 0) : coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot c) Z = Z := by
  funext α ω
  simp [coreArithmeticDef_2882, coreArithmeticDef_1782, hc]

private theorem combinatorics_graph_eq_lem_6194 {top bot : B → σ} (hs : IsPrimeInjNePred top bot)
    (c : B → ℤ) (Z : σ → convexMeasureDef_228) (β : B) :
    coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [coreArithmeticDef_2882, coreArithmeticDef_1782, hs.2]

private theorem combinatorics_graph_mem_lem_230 [DecidableEq B] {top bot : B → σ}
    (hs : IsPrimeInjNePred top bot) (c : B → ℤ) (Z : σ → convexMeasureDef_228) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      convexMeasureDef_582 (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [convexMeasureDef_582, combinatorics_graph_eq_lem_6194 hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, coreArithmeticDef_2882, coreArithmeticDef_1782, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, coreArithmeticDef_2882, coreArithmeticDef_1782]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end SurjValStruct2

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}

theorem CombinatoricsGraphNs1010.combinatorics_graph_prop_of_exp_card_lem (h : K.CombinatoricsGraphNs1010) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → convexMeasureDef_228} {z : σ → ℝ}
    (hs : IsPrimeInjNePred top bot) (hB : Fintype.card B ≤ K.Q) (IsConvexMeasureExistsPred82 : IsConvexMeasureLePred44 Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.val_fld_3760) ≤ Real.exp (z (top β))) :
    ∃ g : SchemesCurvesNs400, IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, h_step_hyp_61964⟩ := core_arithmetic_eq_lem_20226
  set ε := 2 * Real.exp (-K.val_fld_3760)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.val_fld_3760 + (-K.val_fld_3760 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.val_fld_3760) * Real.exp (-K.val_fld_3760 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.val_fld_3760)) *
            Real.exp (-K.val_fld_3760 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.val_fld_3760 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      IsConvexMeasureLePred44 (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [combinatorics_graph_eq_lem_3530] using IsConvexMeasureExistsPred82
    | insert b s hb ih =>
      rw [combinatorics_graph_mem_lem_230 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := h_step_hyp_1214 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := h_step_hyp_61964 Z _ z 0 _ IsConvexMeasureExistsPred82 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.core_arithmetic_le_lem_3370 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.val_fld_3760) := Real.exp_pos _
  nlinarith [h.normDef_24.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem combinatorics_graph_iff_lem_218 {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : IsPrimeInjNePred top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l) :
    K.CoreArithmeticNs3568 (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot c) Z) a y e i m ↔ K.CoreArithmeticNs3568 Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, -⟩ :=
    CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, CoreArithmeticNs3958.CoreArithmeticNs2784 K.level
      (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ CoreArithmeticNs3958.CoreArithmeticNs2784 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [combinatorics_graph_eq_lem_3530]
    | insert b s hb ih =>
      rw [combinatorics_graph_mem_lem_230 hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, convexMeasureDef_582]
      · have h := h_step_hyp_1214 K.level
          (coreArithmeticDef_2882 (coreArithmeticDef_1782 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem combinatorics_graph_iff_lem_40 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : MatrixLinearNs1586 dep → convexMeasureDef_228) (z : ι → ℤ) (s t : WittSubspaceNs122 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0) :
    K.CoreArithmeticNs3568 (G.matrix_linear_exists_lem dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.CoreArithmeticNs3568 F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.matrix_linear_exists_lem dep z F =
      coreArithmeticDef_2882 (coreArithmeticDef_1782 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) (fun β => (β, true))
        fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.matrix_linear_exists_lem, coreArithmeticDef_2882, coreArithmeticDef_1782]
  rw [hfr]
  refine combinatorics_graph_iff_lem_218 _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end CombinatoricsGraphNs514

end ExplicitBounds.CoreArithmeticNs3364
