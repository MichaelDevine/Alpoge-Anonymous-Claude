import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs3066
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = (1 : Order.CoreArithmeticNs212 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.CoreArithmeticNs212 d) :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private theorem core_arithmetic_mem_lem_820 (i : Fin d) (x : Order.CoreArithmeticNs212 d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]

private theorem abs_lt_lem_320 {e : Sym2 V} {v : V} (h : v ∈ e) : matrix_lt_lem e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrix_lt_lem, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem abs_eq_lem_720 {e : Sym2 V} {v : V} (h : v ∉ e) : matrix_lt_lem e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrix_lt_lem, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem tensor_liouville_eq_lem_16 (e : Sym2 V) (v : V) : matrix_lt_lem e (matrix_lt_lem e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrix_lt_lem]

private theorem core_arithmetic_iff_lem_154 (e : Sym2 V) (v : V) : matrix_lt_lem e v ∈ e ↔ v ∈ e :=
  ⟨fun h => tensor_liouville_eq_lem_16 e v ▸ abs_lt_lem_320 h, abs_lt_lem_320⟩

private theorem core_arithmetic_eq_lem_9518 (e : Sym2 V) (v : V) : (matrix_lt_lem e)⁻¹ v = matrix_lt_lem e v := by
  rw [Perm.inv_eq_iff_eq, tensor_liouville_eq_lem_16]

private theorem core_arithmetic_eq_lem_19240 (e : Sym2 V) (σ : Perm V) (v : V) :
    matrix_lt_lem (e.map σ) v = σ (matrix_lt_lem e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [matrix_lt_lem, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem polynomial_rings_mem_of_mvpoly_poly_lem (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem core_arithmetic_eq_lem_8070 (hW : IsCombinatoricsGraphMemPred) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (hφ : IsCoreArithmeticEqPred504 a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (matrix_lt_lem (ε a))) (c : V → Order.CoreArithmeticNs212 (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.CoreArithmeticNs212 (d + 2))
    (hg : g ∈ core_arithmetic_prop_lem_12 {a, b}) : ∀ v,
    combinatoricsGraphDef_16 ε' v (φ g) = combinatoricsGraphDef_16 ε v g ∧ derivDef_8 ε' v (φ g) = (c v)⁻¹ * φ (derivDef_8 ε v g) * c (combinatoricsGraphDef_16 ε v g) := by
  have d1 : ∀ e w, combinatoricsGraphDef_16 e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, derivDef_8 e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, combinatoricsGraphDef_16 e w (gen i) = matrix_lt_lem (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have matrixLinearDef_900 : ∀ e w i, derivDef_8 e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have matrixLinearDef_510 : ∀ e w x y, combinatoricsGraphDef_16 e w (x * y) = combinatoricsGraphDef_16 e (combinatoricsGraphDef_16 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, derivDef_8 e w (x * y) = derivDef_8 e w x * derivDef_8 e (combinatoricsGraphDef_16 e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, combinatoricsGraphDef_16 ε' v (φ (gen i)) = combinatoricsGraphDef_16 ε v (gen i) ∧
      derivDef_8 ε' v (φ (gen i)) = (c v)⁻¹ * φ (derivDef_8 ε v (gen i)) * c (combinatoricsGraphDef_16 ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, matrixLinearDef_900, matrixLinearDef_900, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, abs_lt_lem_320 hA, hφ.2.1]
      · simp [hA, abs_eq_lem_720 hA]
    · rw [hφ.2.2.1]
      simp only [matrixLinearDef_510, lm, dg, matrixLinearDef_900, h1, h2, polynomial_rings_mem_of_mvpoly_poly_lem, core_arithmetic_eq_lem_19240, core_arithmetic_eq_lem_9518, tensor_liouville_eq_lem_16, core_arithmetic_iff_lem_154]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have h_eq_hyp_1930 := abs_lt_lem_320 hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : matrix_lt_lem (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, h_eq_hyp_1930, hc, hφ.2.2.1, core_arithmetic_eq_lem_11158, core_arithmetic_mem_lem_820, mul_assoc, core_arithmetic_eq_lem_5416]
      · rw [abs_eq_lem_720 hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, core_arithmetic_eq_lem_5416]
  unfold core_arithmetic_prop_lem_12 at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [core_arithmetic_eq_lem_11158]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨core_arithmetic_eq_lem_3242, val_fld_1682⟩ := ihx v
    obtain ⟨has_deriv_eq_lem_62, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := ihy (combinatoricsGraphDef_16 ε v x)
    rw [map_mul, matrixLinearDef_510, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, matrixLinearDef_510, lm, core_arithmetic_eq_lem_3242, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem core_arithmetic_mem_lem_1050 (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.CoreArithmeticNs212 (d + 2)))
    (hφ : IsCoreArithmeticEqPred504 a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (matrix_lt_lem (ε a))) (v : V)
    (g : Order.CoreArithmeticNs212 (d + 2)) (hg : g ∈ core_arithmetic_prop_lem_12 {a, b}) :
    combinatoricsGraphDef_16 ε' v (φ g) = combinatoricsGraphDef_16 ε v g ∧
      derivDef_8 ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (derivDef_8 ε v g) *
        (if combinatoricsGraphDef_16 ε v g ∈ ε b ∧ combinatoricsGraphDef_16 ε v g ∉ ε a then gen b else 1) :=
  core_arithmetic_eq_lem_8070 hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs826.CoreArithmeticNs3066
