module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisLatticeNs2

section Lattice
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_ne_lem_76 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    arithmeticAction M.W (matrixDef_274 K e) x = x ∘ e.symm := by
  funext k
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (e.symm k)]
  · simp [matrixDef_274]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [matrixDef_274, this]
  · simp

theorem artin_galois_eq_lem_9514 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e)).map (matrixDef_274 K e) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U := by
  ext y
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx
    have := hx (e.symm j)
    simpa [matrix_linear_ne_lem_76] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
      intro a
      simpa using hy (e a)
    · rw [matrix_linear_ne_lem_76]
      funext k
      simp

theorem artin_galois_eq_lem_1248 {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim U V) = (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).convex_measure_eq_lem_4092 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V) := by
  ext x
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, ConvexMeasureNs2026.matrix_linear_iff_lem_502, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem artin_galois_eq_lem_8150 (V : Unit → M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem V = V () := by
  ext x
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem artin_galois_eq_zero_lem_324 {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_prop_lem_552 {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.ConvexMeasureNs104 (U j)) :
    h.W.ConvexMeasureNs104 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) :=
  ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 hU

theorem artin_galois_eq_zero_lem_620 {α : Type} [Fintype α] : h.sumDef_304 (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.sumDef_304
  rw [map_bot, h.deg.matrix_linear_eq_zero_lem_1686, zero_div]

def IsSumEqPred2 (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.ConvexMeasureNs104 (U j)) → h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, h.sumDef_304 (U j)

theorem artin_galois_eq_lem_4512 {α : Type} [Fintype α] [IsEmpty α] : IsSumEqPred2 h α := by
  intro U _
  rw [artin_galois_eq_zero_lem_324, artin_galois_eq_zero_lem_620, Finset.univ_eq_empty, Finset.sum_empty]

theorem artin_galois_eq_lem_9032 : IsSumEqPred2 h Unit := by
  intro U _
  rw [artin_galois_eq_lem_8150, Fintype.sum_unique]

theorem artin_galois_prop_lem_2136 {α β : Type} [Fintype α] [Fintype β] (ha : IsSumEqPred2 h α) (hb : IsSumEqPred2 h β) :
    IsSumEqPred2 h (α ⊕ β) := by
  intro U hU
  have hw1 := artin_galois_prop_lem_552 h (U ∘ Sum.inl) fun j => hU _
  have core_arithmetic_exists_lem_718 := artin_galois_prop_lem_552 h (U ∘ Sum.inr) fun j => hU _
  calc h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = h.sumDef_304 ((ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ Sum.inl)).convex_measure_eq_lem_4092 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ Sum.inr))) := by
        rw [← artin_galois_eq_lem_1248, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.sumDef_304 (U (.inl a)) + ∑ b, h.sumDef_304 (U (.inr b)) := by
        classical
        rw [Ext.artin_galois_eq_lem_3012 h _ _ hw1 core_arithmetic_exists_lem_718, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.sumDef_304 (U j) := (Fintype.sum_sum_type fun j => h.sumDef_304 (U j)).symm

theorem artin_galois_prop_lem_1432 {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : IsSumEqPred2 h α) :
    IsSumEqPred2 h β := by
  intro U hU
  classical
  have hw := artin_galois_prop_lem_552 h (U ∘ e) fun j => hU _
  calc h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = h.sumDef_304 ((ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e)).map (matrixDef_274 L e)) := by rw [artin_galois_eq_lem_9514]
    _ = h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e)) := Ext.artin_galois_eq_lem_8022 h e _ hw
    _ = ∑ a, h.sumDef_304 (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.sumDef_304 (U b) := Equiv.sum_comp e (fun b => h.sumDef_304 (U b))

theorem sum_eq_of_abs_lem_2 : ∀ n : ℕ, IsSumEqPred2 h (Fin n)
  | 0 => artin_galois_eq_lem_4512 h
  | n + 1 => artin_galois_prop_lem_1432 h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (artin_galois_prop_lem_2136 h (sum_eq_of_abs_lem_2 n) (artin_galois_eq_lem_9032 h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sum_eq_lem_1308 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.ConvexMeasureNs104 (U j)) :
    h.sumDef_304 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, h.sumDef_304 (U j) :=
  artin_galois_prop_lem_1432 h (Fintype.equivFin κ).symm (sum_eq_of_abs_lem_2 h _) U hU

end ArtinGaloisLatticeNs2
end AnalyticZeroFree.Field
