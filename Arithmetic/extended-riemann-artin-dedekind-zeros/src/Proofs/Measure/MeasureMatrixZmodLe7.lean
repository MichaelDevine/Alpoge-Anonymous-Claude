module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.AuxNs4919

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem aux_le_lem_6276 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono fun ω hω => h ω hω

private theorem aux_le_lem_3430 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem sum_le_of_finset_lem_88 {ι : Type} (s : Finset ι) (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, aux_sym_297 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : aux_sym_297 (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ aux_sym_297 (fun _ => False) :=
      aux_le_lem_6276 fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [aux_sym_297]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : aux_sym_297 (fun ω => ∃ j ∈ insert i s, A j ω) ≤ aux_sym_297 (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine aux_le_lem_6276 fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := aux_le_lem_3430 (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zmod_le_of_matrix_card_lem {sc : AuxStruct286} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {X' : ∀ α, aux_sym_1797 → ZMod (q' α)} (hX : AuxNs2909 fun ω α => X α ω)
    (h_step_26865 : ∀ α, aux_sym_297 (fun ω => aux_sym_1850 (X' α) ω ≠ ∑ β, g α β * aux_sym_1850 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) ∧
      (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, aux_sym_297 (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        aux_sym_4713 _ (aux_sym_1850 (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with h_step_11421
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 := h_step_14050.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.fld_2523.trans (pow_le_one₀ h0 h1)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_43576 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) h_step_43370 _
  have aux_sym_2439 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_41736 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right h_step_43576 (aux_sym_2439 α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have aux_sym_3753 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := h_step_41736 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (aux_sym_3753 α).trans (by linarith)
    rw [div_le_one (aux_sym_2439 α)] at h2
    exact_mod_cast h2
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 hX hm
  refine ⟨E, h_step_50981, fun α => (h_step_42209 α).trans (aux_sym_3753 α), fun α => ?_⟩
  have h_step_21078 : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      aux_sym_4713 _ (aux_sym_1850 (X' α)) ω →
      aux_sym_1850 (X' α) ω ≠ ∑ β, g α β * aux_sym_1850 (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (X β)) ω := by
    intro ω aux_sym_8036
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply aux_sym_8036
    simp only [aux_sym_4713, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => h_step_41736 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_11421] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (aux_le_lem_6276 h_step_21078).trans (aux_le_lem_3430 _ _)
  have s2 : aux_sym_297 (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (X β)) ω) ≤
      ∑ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (X β)) ω) :=
    sum_le_of_finset_lem_88 Finset.univ fun β ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (X β)) ω
  have aux_sym_7098 : ∑ β, aux_sym_297 (fun ω => E β ω ≠ aux_sym_4713 _ (aux_sym_1850 (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => h_step_42209 β).trans hsum
  linarith [h_step_26865 α]

end aux_sym_10207.AuxNs204.AuxNs4919
