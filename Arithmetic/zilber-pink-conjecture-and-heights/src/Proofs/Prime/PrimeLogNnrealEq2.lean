module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Finset.NnrealFinsetSumEq16
public import Proofs.Prime.PrimeLogFinsetLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs26
variable (ω : AuxNs26)

theorem sum_eq_of_finset_lem_168 {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact NnrealFinsetNs7.sum_eq_of_finset_lem_168 ω h

theorem AuxNs6603.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.AuxNs6603 ε' Q' := by
  exact NnrealFinsetNs7.AuxNs6603.mono ω h hε hQ

theorem aux_lem_2689 {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.AuxNs6603 0 Q := by
  exact NnrealFinsetNs7.aux_lem_2689 ω h

theorem AuxNs6603.aux_decl_400 {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (h' : ω.AuxNs6603 ε' Q') :
    ω.AuxNs6603 (ε + ε') fun P => Q P ∧ Q' P := by
  exact NnrealFinsetNs7.AuxNs6603.aux_decl_400 ω h h'

theorem mem_of_finset_lem_74 {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.AuxNs6603 (ε i) (Q i)) : ω.AuxNs6603 (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact NnrealFinsetNs7.mem_of_finset_lem_74 ω s ε Q h

theorem lt_of_log_sum_lem (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.AuxNs6603 (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold AuxNs6603
  have h_step_416 : 0 < K * ω.Λ := mul_pos hK ω.fld_258
  have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.aux_sym_8096 P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (aux_sym_5417 P)

theorem AuxNs6603.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  unfold AuxNs6603 at h
  rw [Finset.filter_true_of_mem (fun P hP => aux_sym_8036 P hP), ω.aux_sym_7409] at h
  linarith

theorem AuxNs6603.le_of_sum_lem_14 {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.AuxNs6603 ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  unfold AuxNs6603 at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.aux_sym_7409] at hsplit
  have h_step_21078 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have h_step_52168 : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have h_step_13643 : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos aux_sym_3246
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (aux_sym_8036 P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (aux_sym_8036 P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h_step_52168 (div_nonneg hB0 h_step_13643.le)
    linarith

theorem sum_le_lem_401 {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact NnrealFinsetNs7.sum_le_lem_401 ω h

end AuxNs26

theorem log_sum_iff_lem {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : AuxNs26,
    ω.S = finsetDef_75 x (4 * x) ∧ ω.Λ = ∑ P ∈ finsetDef_75 x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.AuxNs381 x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.AuxNs6603 ε Q ↔ AuxNs6862 x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ finsetDef_75 x (4 * x), Real.log P with h_step_46987
  have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ finsetDef_75 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primeFinsetDef_14 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primeFinsetDef_14 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have h_step_42243 : x ≤ Λ₀ := by
    rw [heq]
    exact aux_sym_9833.PrimeLogNs3.prime_log_le_lem_18 hx
  have h_step_53572 : 0 < Λ₀ := by linarith
  refine ⟨⟨finsetDef_75 x (4 * x), fun P => if P ∈ finsetDef_75 x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, h_step_53572,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, h_step_42243, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (aux_sym_5417 P) h_step_53572.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ finsetDef_75 x (4 * x), (if P ∈ finsetDef_75 x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← h_step_46987, div_self h_step_53572.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold AuxNs26.AuxNs6603 AuxNs6862
    show ∑ P ∈ (finsetDef_75 x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ finsetDef_75 x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (finsetDef_75 x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ h_step_53572]

end aux_sym_9833
