import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def zmodZmodDef_218 (u c : ι → ZMod N) : (MatrixLinearNs1586 dep → ZMod N) →+ (MatrixLinearNs1586 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (β, true)
    | (β, true) => u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem surj_prop_of_zmod_lem (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (zmodZmodDef_218 (dep := dep) u c) := by
  intro w
  let x : WittSubspaceNs122 dep → ZMod N := fun β => ((hu (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β + c (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * x β = w (β, false)
    ring
  · show u (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * (((hu (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem zmod_eq_lem_1154 (q : ℕ) (CombinatoricsGraphNs978 : ι → ℕ) (z : ι → ℤ) (E : MatrixLinearNs1586 dep → towerBound → ZMod N) (ω : towerBound) :
    (fun α => absZmodZmodDef_6 q CombinatoricsGraphNs978 z E α ω) =
      zmodZmodDef_218 (fun l => (q : ZMod N) ^ CombinatoricsGraphNs978 l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem core_arithmetic_eq_lem_20600 : IsCoreArithmeticEqPred2466 := by
  intro _ ι _ _ dep N q _ CombinatoricsGraphNs978 z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := surj_prop_of_zmod_lem (dep := dep) (fun l => (q : ZMod N) ^ CombinatoricsGraphNs978 l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 _ hs)
    convert this using 1
    funext ω
    exact zmod_eq_lem_1154 q CombinatoricsGraphNs978 z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω +
          y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * ((q : ZMod N) ^ CombinatoricsGraphNs978 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * E (β, true) ω) =
        E (β, false) ω + (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end Arithmetic2.E.CoreArithmeticNs3364
