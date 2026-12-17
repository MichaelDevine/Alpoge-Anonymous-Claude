module

public import Proofs.Measure.MeasureIntegralFilterEq10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι]
theorem aux_eq_lem_9460 (a : K) : aux_sym_10033.aux_sym_439 (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem det_lem_46 (a : K) : (aux_sym_10033.aux_sym_439 (a : OnePoint K)).det ≠ 0 := by
  simp [aux_eq_lem_9460, Matrix.det_fin_two_of]
theorem aux_lem_11125 {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    aux_sym_10033.aux_sym_439 (c v : OnePoint K) 0 0 * aux_sym_10033.aux_sym_439 (c w : OnePoint K) 0 1 ≠
      aux_sym_10033.aux_sym_439 (c v : OnePoint K) 0 1 * aux_sym_10033.aux_sym_439 (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [aux_eq_lem_9460] using heq : c w = c v).symm)
theorem aux_lem_7496 (U : M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 _ (by norm_num),
    aux_sym_6440.aux_eq_lem_12890 _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h0, h1]
def detDef_13 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    aux_sym_10033.AuxStruct29 M k where
  g v := aux_sym_10033.aux_sym_439 (c v : OnePoint K)
  det v := det_lem_46 (c v)
  aux_sym_6434 := aux_lem_11125 h
  z v := aux_sym_6440.aux_sym_294 (U v)
  R _ := 1
  int v := aux_lem_7496 (U v)
def auxDef_8489 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def nnrealDef_183 (hM : M.aux_sym_127 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((detDef_13 (ν ∘ σ) h fun v => auxDef_8489 ϑ r (z (σ v)) v).h hM).aux_sym_347 (s, 1)).aux_sym_366 (-(r * ϑ))
  else 0
open Classical in
def nnrealDef_38 (hM : M.aux_sym_127 = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((detDef_13 (ν ∘ σ) h fun v => auxDef_8489 ϑ r (z (σ v)) v).h hM).aux_sym_92
  else 0

end aux_sym_4249.aux_sym_1256
