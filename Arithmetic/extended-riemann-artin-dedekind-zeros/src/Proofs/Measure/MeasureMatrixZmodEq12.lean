module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureMatrixZmod16
import Proofs.Measure.MeasurableMeasureIntegrable142
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n r : ℕ}

private theorem eq_of_nnreal_lem_358 {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (i : Fin (r + 1))
    (m : ℕ) : aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U i m - aux_sym_10075 c U i (m + 1)) = (c i m - c i (m + 1)) • aux_sym_4249.AuxNs4096.aux_sym_9676 U := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, aux_sym_10075]
  by_cases h : μ ∈ aux_decl_165 p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : aux_sym_4249.AuxNs4096.aux_sym_9676 U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem eq_of_zmod_nnreal_lem_42 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ aux_decl_165 p) {E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_10075 c U) E = S.aux_sym_113 (aux_sym_4249.AuxNs4096.aux_sym_9676 U) n (fun α ω => E ω α) (aux_sym_10207.AuxNs829.aux_decl_62 n c) := by
  have hpf : aux_sym_8188 p (aux_sym_4249.AuxNs4096.aux_sym_9676 U) := of_measurable_lem_2 hU.measurableSet hUI
  simp only [aux_sym_9833.Cone.aux_decl_413, aux_sym_9833.zmodPrimeNnrealDef_6, aux_sym_4249.AuxNs4096.aux_sym_10109.aux_sym_113]
  refine aux_sym_4249.aux_sym_1256.aux_eq_lem_11186 fun α _ => ?_
  have h_step_23314 : AuxNs2909 fun ω => E ω α := ((aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE).1 α
  calc aux_sym_4518 (Finset.range n) (fun m => S.G (aux_sym_9833.aux_sym_23 p (aux_sym_10075 c U α m - aux_sym_10075 c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = aux_sym_4518 (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (aux_sym_4249.AuxNs4096.aux_sym_9676 U) n (m + 1)
          fun ω => E ω α) :=
        aux_sym_4249.aux_sym_1256.aux_eq_lem_11186 fun m hm => by
          rw [eq_of_nnreal_lem_358 hUI α m, S.aux_eq_lem_8545 hpf _ (Finset.mem_range.1 hm) h_step_23314]
    _ = aux_sym_4518 Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (aux_sym_4249.AuxNs4096.aux_sym_9676 U) n (j + 1)
          fun ω => E ω α) :=
        aux_sym_4249.aux_sym_1256.aux_sym_4366.finset_eq_lem_106 (S.aux_lem_5543 h_step_23314).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem finset_sum_eq_of_nnreal_lem_3 (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m aux_sym_9143 ih =>
    rw [Finset.sum_Ico_succ_top aux_sym_9143, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem finset_sum_le_of_nnreal_lem_3 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), aux_sym_10207.AuxNs829.aux_decl_62 n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then aux_sym_10207.AuxNs829.aux_decl_62 n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := finset_sum_eq_of_nnreal_lem_3 (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end aux_sym_10207.AuxNs829
