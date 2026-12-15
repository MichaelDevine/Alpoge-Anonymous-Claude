import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma core_arithmetic_eq_lem_21914 [Fintype V] (hw : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.CoreArithmeticNs212 (d + 2)) : derivDef_8 ε v h = derivDef_8 ε v g * derivDef_8 ε (combinatoricsGraphDef_16 ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma core_arithmetic_iff_lem_940 [Fintype V] (hw : IsCombinatoricsGraphMemPred) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hφ : CoreArithmeticNs3616 φ ε ε') (v : V) (g h : Order.CoreArithmeticNs212 (d + 2)) :
    derivDef_8 ε' v (φ g) = derivDef_8 ε' v (φ h) ↔ derivDef_8 ε v g = derivDef_8 ε v h := by
  have key := (hφ.2 (combinatoricsGraphDef_16 ε v g) (g⁻¹ * h)).2.1
  rw [core_arithmetic_eq_lem_21914 hw ε' v (φ g) (φ h), core_arithmetic_eq_lem_21914 hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma combinatorics_graph_eq_lem_1160 (ε : Fin d → Sym2 V) : CoreArithmeticNs3616 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma core_arithmetic_eq_lem_454 {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.CoreArithmeticNs212 d)}
    (hφ : CoreArithmeticNs3616 φ ε ε') : CoreArithmeticNs3616 φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma core_arithmetic_iff_lem_136 {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.CoreArithmeticNs212 d)}
    (hφ : CoreArithmeticNs3616 φ ε ε') (hψ : CoreArithmeticNs3616 ψ ε' ε'') : CoreArithmeticNs3616 (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change combinatoricsGraphDef_16 ε'' v (ψ (φ g)) = _ ∧ (derivDef_8 ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.coreArithmeticDef_2784 Order.coreArithmeticDef_330 (derivDef_8 ε'' v (ψ (φ g))) (derivDef_8 ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma abs_ne_lem_26 {e e' : Sym2 V} (he : ¬e.IsDiag) (h : matrix_lt_lem e' = matrix_lt_lem e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem core_arithmetic_eq_lem_16440 : IsWittSubspaceEqPred280 := by
  intro hw d V _ _ ε
  refine ⟨combinatorics_graph_eq_lem_1160 ε, fun φ ε' hφ => ⟨core_arithmetic_eq_lem_454 hφ, fun ψ ε'' hψ => core_arithmetic_iff_lem_136 hφ hψ,
    fun v g => ⟨fun h => core_arithmetic_iff_lem_940 hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.coreArithmeticDef_36 .univ ^ n) = Order.coreArithmeticDef_36 .univ ^ n := by rw [map_zpow, hφ.1]
    have e := core_arithmetic_iff_lem_940 hw hφ v g (Order.coreArithmeticDef_36 .univ ^ n)
    rwa [hc] at e
  · funext i
    exact abs_ne_lem_26 (hd i) (hf i)

end Arithmetic2.MilnorWood.CoreArithmeticNs52
