module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldFinrankEq3

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs5123
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finrank_log_eq_lem_2 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (p : aux_sym_360 L) :
    w.logCardDef_9 p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.logCardDef_9]
  rw [← Module.finrank_eq_card_basis w.b]

theorem aux_le_lem_4177 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (p : aux_sym_360 L) : 0 ≤ w.logCardDef_9 p := by
  rw [finrank_log_eq_lem_2]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_finset_le_lem_35 (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem log_sum_le_of_finset_lem_8 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (M : ℕ) (s : Finset (aux_sym_360 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.logCardDef_9 p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ aux_sym_9833.Field.AuxNs305.finsetDef_126 (L := L) S :=
    fun p hp => (aux_sym_9833.Field.AuxNs305.iff_of_finset_lem_12 S p).2 ((hS _).2 (hs p hp))
  have h := aux_sym_9833.Field.AuxNs305.finrank_log_mem_of_finset_lem (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have h_step_14570 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.logCardDef_9 p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ aux_sym_9833.Field.AuxNs305.finsetDef_126 (L := L) S,
          w.logCardDef_9 p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (aux_le_lem_4177 w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => aux_sym_8606 L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [finrank_log_eq_lem_2]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have h_step_31127 : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast h_step_31127)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (log_finset_le_lem_35 M)) h_step_14570
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem log_sum_le_of_finset_lem_19 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (Q : ℕ) (s : Finset (aux_sym_360 L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.logCardDef_9 p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ aux_sym_9833.Field.AuxNs305.finsetDef_126 (L := L) {p₀.1.P} := fun p hp => by
      rw [aux_sym_9833.Field.AuxNs305.iff_of_finset_lem_12, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := aux_sym_9833.Field.AuxNs305.finrank_log_mem_of_finset_lem (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.logCardDef_9 p
        ≤ ∑ p ∈ aux_sym_9833.Field.AuxNs305.finsetDef_126 (L := L) {p₀.1.P}, w.logCardDef_9 p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => aux_le_lem_4177 w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => aux_sym_8606 L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [finrank_log_eq_lem_2, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end aux_sym_10207.AuxNs5123

end
