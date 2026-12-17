module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.MeasurableMeasureNs106
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem nnreal_le_lem_46 (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [aux_decl_837, aux_sym_3755]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem aux_eq_zero_lem_795 {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : finsetDef_111 r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [nnreal_le_lem_46, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem aux_le_lem_6060 {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i j μ ≤ finsetDef_111 r k f i j μ :=
  Finset.le_sup (f := fun k' => aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def aux_sym_217 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem aux_sym_3005 (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ ≤ aux_sym_217 r k f i μ ∨
        aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ ≤ finsetDef_111 r k f i j μ) ∧
      (finsetDef_111 r k f i j μ ≤ aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ ∨
        aux_sym_217 r k f i μ ≤ aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [nnreal_le_lem_46]
  unfold aux_sym_217
  by_cases aux_sym_10077 : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos aux_sym_10077]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (aux_le_lem_6060 (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [nnreal_le_lem_46, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), aux_eq_zero_lem_795 (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), aux_eq_zero_lem_795 (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg aux_sym_10077, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem measurable_nnreal_le_lem (hf : AuxNs3906 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ aux_decl_165 p, aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        finsetDef_111 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ aux_decl_165 p, min (finsetDef_111 r k f i j μ) (c i μ) ≤
        min (aux_decl_837 r (k + 1) (aux_sym_3755 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨aux_sym_217 r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (aux_sym_3005 hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (aux_sym_3005 hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end aux_sym_10207.aux_sym_305.MeasurableMeasureNs106
