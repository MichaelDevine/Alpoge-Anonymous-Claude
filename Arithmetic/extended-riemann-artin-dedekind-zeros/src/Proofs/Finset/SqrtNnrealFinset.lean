module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.SqrtNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs259

theorem aux_lem_21603 {w : AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : AuxStruct302 w (Box fun _ : σ => Q)} {y : AuxStruct302 w (Box fun _ : σ => q)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Le zmodDef_292 ξ y (δ * Real.sqrt (Fintype.card σ))) :
    Le zmodDef_292 (nnrealDef_57 r ξ) (nnrealDef_57 r y) (r * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) := by
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  have h1 := AuxNs207.sqrt_sum_lem_2 fun l : Fin (r + 1) => AuxNs207.aux_lem_6993 h (((r - (l : ℕ) : ℕ) : ℝ≥0))
  have h2 := AuxNs207.aux_lem_28672 (AuxNs207.aux_lem_17874 h1 (zmodDef_82 σ r Q))
    (AuxNs207.aux_lem_18682 (zmodDef_82 σ r q))
  refine AuxNs207.aux_lem_29511 h2 ?_
  have hbound : ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 ≤
      ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
    calc ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2
        ≤ ∑ _l : Fin (r + 1), ((r : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 := by
          gcongr with l
          exact_mod_cast Nat.sub_le r l
      _ = ((r : ℝ) + 1) * ((r : ℝ) ^ 2 * δ ^ 2 * (Fintype.card σ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          ring
      _ = ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2)
      ≤ Real.sqrt (((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = (r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1))) := Real.sqrt_sq (by positivity)

end aux_sym_10207.AuxNs259.SqrtNnrealNs4
