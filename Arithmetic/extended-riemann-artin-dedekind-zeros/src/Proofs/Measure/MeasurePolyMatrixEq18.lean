module
public import Proofs.Measure.MeasureIntegrableIntegralLe55

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
open AuxStruct26 AuxStruct26.Sub

private theorem aux_eq_lem_9750 (q : ℕ) (x : Fin (q + 1) → M.W) :
    aux_sym_47 M.W (aux_sym_271 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [aux_sym_9294, aux_sym_271]
private theorem aux_eq_lem_5419 (q : ℕ) : aux_sym_271 K (q + 1) 0 = aux_sym_271 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [aux_sym_271, trunc, Matrix.mul_apply, eq_comm]

namespace AuxNs4727
variable (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem aux_le_lem_9716 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_212 g (q + 1) X ≤
    aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X 0) + 𝔟.matrixDef_212 g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have aux_sym_5181 : 𝔟.aux_sym_3864 g (q + 1) ⊓ aux_sym_3244 (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).aux_sym_254 (aux_sym_271 K (q + 1) 0) =
      𝔟.aux_sym_3864 g (q + 1) ⊓ aux_sym_3244 fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_9750, AuxStruct26.Sub.aux_sym_334, aux_iff_lem_857,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 g (q + 1) ⊓ aux_sym_3244 fun i : Fin (q + 1) => Y i) = 𝔟.matrixDef_212 g q fun i => X (i + 1) :=
    (𝔟.eq_of_det_lem_56 hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have aux_sym_5060 : (𝔟.aux_sym_3864 g (q + 1) ⊓ aux_sym_3244 fun i : Fin (q + 1) => X i).map (aux_sym_271 K (q + 1) 0) ≤
      𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X 0 := by
    refine le_inf ((Sub.aux_lem_91 _ inf_le_left).trans_eq ?_) ?_
    · rw [aux_eq_lem_5419, ← Sub.aux_eq_lem_195, 𝔟.aux_eq_lem_2829 hg (by omega), 𝔟.aux_eq_lem_3651 hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [aux_eq_lem_9750]
      exact (aux_iff_lem_857 _ x).1 hx.2 0
  rw [matrixDef_212, aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_271 K (q + 1) 0), aux_sym_5181, hY]
  gcongr
  exact aux_sym_3844.aux_sym_4351.monotone aux_sym_5060

theorem sum_le_lem_416 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_212 g q X ≤ ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [aux_eq_zero_lem_1605]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.aux_le_lem_9716 hg q X).trans (by simpa using ih _)

theorem aux_eq_lem_4062 : aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_347 (aux_sym_1536 g)) = 𝔟.aux_sym_332 := by
  refine 𝔟.aux_sym_5305 fun h => hg ?_
  simp_all [aux_sym_1536, Matrix.det_fin_two]

theorem sum_eq_lem_659 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrixDef_212 g q X = ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_1536 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.aux_eq_zero_lem_1605]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.eq_of_det_lem_56 hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, aux_sym_3844.aux_eq_zero_lem_1398]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.aux_eq_zero_lem_1605, 𝔟.aux_eq_lem_4062 hg] using
        𝔟.eq_of_det_lem_49 hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem aux_le_lem_1261 (z : M.F) (q : ℕ) : 𝔟.matrixDef_181 g z q ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z * q := by
  set S := 𝔟.aux_sym_347 (aux_sym_1536 g)
  have hc (y : M.F) (a : ℝ) : (const S).matrixDef_223 g q y a = ∑ i : Fin q, aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ y.step (a - i)) := by
    rw [matrixDef_223, matrixDef_212, aux_eq_lem_8431 S hg, aux_eq_lem_2707, sum_eq_lem_866]
  have h0 (a : ℝ) : 𝔟.matrixDef_223 g q 0 a = (const S).matrixDef_223 g q 0 a := by
    rw [hc, matrixDef_223, 𝔟.sum_eq_lem_659 hg]
    intro i
    simp only [aux_sym_6440.aux_sym_8603]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← eq_of_det_lem_55 hg S, integral_of_matrix_lem, integral_of_matrix_lem]
  refine integral_mono (𝔟.integrable_of_matrix_lem g q z 0) ((const S).integrable_of_matrix_lem g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.sum_le_lem_416 hg q _

theorem aux_le_lem_9326 (z : M.F) : 𝔟.aux_sym_281 g z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (aux_sym_1536 g))) z :=
  le_of_tendsto (𝔟.tendsto_nhds_lem_103 hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.aux_le_lem_1261 hg z q)⟩)

end AuxNs4727
end aux_sym_10033
end aux_sym_4249
