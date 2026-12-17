module

public import Proofs.Measure.MeasurePolyMatrixEq6

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
open AuxStruct26 AuxStruct26.Sub

private theorem aux_eq_lem_9750 (q : ℕ) (x : Fin (q + 1) → M.W) : aux_sym_47 M.W (aux_sym_271 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [aux_sym_9294, aux_sym_271]

private theorem aux_eq_lem_5419 (q : ℕ) : aux_sym_271 K (q + 1) 0 = aux_sym_271 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, aux_sym_271, trunc, eq_comm]

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_le_lem_9716 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_212 g (q + 1) X ≤
    aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X 0) + 𝔟.matrixDef_212 g q fun i => X (i + 1) := by
  have lead : (𝔟.aux_sym_3864 g (q + 1)).map (aux_sym_271 K (q + 1) 0) = 𝔟.aux_sym_347 (aux_sym_1536 g) := by
    rw [aux_eq_lem_5419, ← Sub.aux_eq_lem_195, 𝔟.aux_eq_lem_2829 hg (by omega), 𝔟.aux_eq_lem_3651 hg]
  have aux_sym_5108 := 𝔟.eq_of_det_lem_56 hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at aux_sym_5108
  rw [← aux_sym_5108, matrixDef_212, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_271 K (q + 1) 0), matrixDef_212, inf_assoc]
  refine add_le_add (aux_sym_3844.aux_sym_4351.monotone ((le_of_matrix_lem_2 _ _ _).trans (inf_le_inf lead.le ?_)))
    (aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_left _ fun x hx => (aux_iff_lem_857 _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [aux_eq_lem_9750]
    exact (aux_iff_lem_857 _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (aux_iff_lem_857 _ x).1 hx.1 i.succ) i
    exact aux_eq_lem_9750 q x ▸ hx.2

theorem sum_le_lem_416 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_212 g q X ≤ ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [aux_eq_zero_lem_1605]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.aux_le_lem_9716 hg q X).trans (add_le_add_right (ih _) _)

theorem aux_eq_lem_4062 : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 (aux_sym_1536 g)) = 𝔟.aux_sym_332 := by
  simpa [matrixDef_212, aux_eq_lem_13467, 𝔟.aux_eq_lem_8157 hg] using (𝔟.eq_of_det_lem_28 hg fun _ => ⊤).symm

theorem sum_eq_lem_659 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrixDef_212 g q X = ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [aux_eq_zero_lem_1605]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.eq_of_det_lem_56 hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, aux_sym_3844.aux_eq_zero_lem_1398]
    · simp [matrixDef_212, h, aux_eq_lem_13467, 𝔟.aux_eq_lem_8157 hg, 𝔟.aux_eq_lem_4062 hg]

theorem aux_le_lem_1261 (z : M.F) (q : ℕ) : 𝔟.matrixDef_181 g z q ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z * q := by
  have const : ∀ (y : M.F) a, (AuxNs4727.const (𝔟.aux_sym_347 (aux_sym_1536 g))).matrixDef_223 g q y a =
      ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [matrixDef_223, matrixDef_212, aux_eq_lem_8431 _ hg, aux_eq_lem_2707, sum_eq_lem_866]
  rw [← eq_of_det_lem_55 hg, integral_of_matrix_lem, integral_of_matrix_lem]
  refine integral_mono (integrable_of_matrix_lem _ g q z 0) (integrable_of_matrix_lem _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.sum_le_lem_416 hg q fun i => z.step (a - i))
    (𝔟.sum_eq_lem_659 hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => aux_sym_6440.aux_eq_lem_12571 (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (aux_sym_6440.aux_eq_lem_3421 h)

theorem aux_le_lem_9326 (z : M.F) : 𝔟.aux_sym_281 g z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z := by
  refine le_of_tendsto (𝔟.tendsto_nhds_lem_103 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.aux_le_lem_1261 hg z q)

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
