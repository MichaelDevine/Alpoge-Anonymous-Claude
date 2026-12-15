module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
namespace ConvexMeasureNs1094

def convexMeasureDef_614 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem convex_measure_eq_lem_4182 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem convex_measure_prop_lem_708 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) :
    ConvexMeasureNs1910 n (convexMeasureDef_614 a c) := by
  obtain ⟨ham, ⟨A, hA⟩, matrix_det_le_of_cont_lem, h_eventually_hyp_194⟩ := ha
  obtain ⟨abs_eq_lem_1044, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (abs_eq_lem_1044 m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold convexMeasureDef_614
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold convexMeasureDef_614
    gcongr
    · exact matrix_det_le_of_cont_lem m μ
    · exact hcd m μ
  · funext μ
    simp [convexMeasureDef_614, h_eventually_hyp_194 m hm, hcz m hm]

section CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem convex_measure_eq_of_zmod_lem_160 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n a fun o α => E α o) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem CombinatoricsGraphNs232.cone_2
  simp only [dif_pos hP]
  rw [convex_measure_eq_lem_4208]

theorem zmod_eq_lem_1148 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, E₁] := by
  rw [convex_measure_eq_of_zmod_lem_160 w hP, convex_measure_eq_of_zmod_lem_160 w hP]
  congr 1
  have hA : ∀ α, ConvexMeasureNs1910 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.zmod_eq_lem_790 (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem convex_measure_eq_of_zmod_lem_228 (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![F₀, F₁] = w.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![F₁, F₀] := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
  rw [core_arithmetic_eq_lem_11726, core_arithmetic_eq_lem_11726]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact convex_measure_eq_lem_5090 _ _

theorem convex_measure_eq_of_zmod_lem_360 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {F : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n)}
    (hF : MatrixLinearNs1134 fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.ideal_mem_of_mvpoly_poly_lem P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.ideal_mem_of_mvpoly_poly_lem P n ![c, a] F =
      w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_614 a c, convexMeasureDef_614 a c] F := by
  have hA : ∀ α, ConvexMeasureNs1910 n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, ConvexMeasureNs1910 n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [convex_measure_eq_of_zmod_lem_160 w hP, convex_measure_eq_of_zmod_lem_160 w hP, convex_measure_eq_of_zmod_lem_160 w hP, ← Core.convex_measure_eq_zero_lem_566, ← Core.convex_measure_eq_zero_lem_566, ← Core.convex_measure_eq_lem_510,
    ← Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P hP) hA _ hF, ← Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P hP) hB _ hF]
  have e1 := Cone.convex_measure_eq_lem_3290 (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => convex_measure_eq_lem_4182 (hA α) _) (fun α => convex_measure_eq_lem_4182 (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [convexMeasureDef_614] <;> ring

end CombinatoricsGraphNs232

theorem convex_measure_eq_of_zmod_lem_308 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → towerBound → ZMod m}
    {V : σ → towerBound → ℤ} (h : CombinatoricsGraphNs150 τ E V) (hV : ∀ α, Loc (V α)) (g : convexMeasureDef_312) :
    CombinatoricsGraphNs150 τ (fun α => convex_measure_eq_lem_1760 g (E α)) (fun α => convex_measure_eq_lem_1760 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.convex_measure_eq_lem_1760 g
  · have hloc : Loc fun o => E α o ≠ matrixLinearDef_666 m (V α) o :=
      ((h.1.1.comp fun x => x α).mvpoly_poly_eq_lem_28 ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := convex_measure_eq_lem_3330 g hloc
    calc card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g (E α) o ≠ matrixLinearDef_666 m (convex_measure_eq_lem_1760 g (V α)) o) = card_abs_prod_le_lem (convex_measure_eq_lem_1760 g fun o => E α o ≠ matrixLinearDef_666 m (V α) o) := rfl
      _ = card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 m (V α) o) := this
      _ ≤ τ := h.2 α

end ConvexMeasureNs1094
end AnalyticZeroFree
