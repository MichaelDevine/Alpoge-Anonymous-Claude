module
public import Proofs.Measure.MeasureIntegralZmodDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace LogNnrealNs5

variable {m : ℕ}

def pp (Q : Fin m → Nat.Primes) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < j), (Q i : ℕ)

theorem finset_prod_lt_lem_6 (Q : Fin m → Nat.Primes) (j : Fin m) :
    ∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) = pp Q j := by
  unfold pp
  congr 1

theorem aux_lt_lem_950 (Q : Fin m → Nat.Primes) (j : ℕ) : 0 < pp Q j :=
  Finset.prod_pos fun i _ => (Q i).2.pos

theorem aux_le_lem_5303 (Q : Fin m → Nat.Primes) {i j : ℕ} (h : i ≤ j) : pp Q i ≤ pp Q j := by
  unfold pp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k _ _
    exact (Q k).2.one_lt.le

theorem aux_eq_lem_3536 (Q : Fin m → Nat.Primes) {j : ℕ} (hj : j < m) :
    pp Q (j + 1) = pp Q j * (Q ⟨j, hj⟩ : ℕ) := by
  unfold pp
  have h := Finset.prod_insert (f := fun i : Fin m => (Q i : ℕ))
    (s := Finset.univ.filter (fun i : Fin m => (i : ℕ) < j)) (a := ⟨j, hj⟩) (by simp)
  rw [mul_comm, ← h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem prod_eq_lem_147 (Q : Fin m → Nat.Primes) : pp Q m = ∏ i, (Q i : ℕ) := by
  unfold pp
  congr 1
  ext i
  simp

theorem aux_eq_lem_4899 (Q : Fin m → Nat.Primes) (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    pp (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = pp Q j := by
  have hj' : ¬ m < j := not_lt.2 hj
  simp only [pp, Finset.prod_filter, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.val_last, hj', ↓reduceIte, mul_one]

theorem log_le_lem_28 (Q : Fin m → Nat.Primes) (hQ : ∀ i, 1 ≤ Real.log ((Q i : ℕ) : ℝ)) :
    ∀ j ≤ m, (j : ℝ) ≤ Real.log (pp Q j) := by
  intro j
  induction j with
  | zero => intro _; simp [pp]
  | succ j ih =>
    intro hj
    have hlt : j < m := hj
    rw [aux_eq_lem_3536 Q hlt, Nat.cast_mul, Real.log_mul (by exact_mod_cast (aux_lt_lem_950 Q j).ne')
      (by exact_mod_cast (Q ⟨j, hlt⟩).2.pos.ne'), Nat.cast_succ]
    linarith [ih hlt.le, hQ ⟨j, hlt⟩]

theorem aux_le_lem_1433 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (h : P ∈ finsetDef_75 x y) :
    x ≤ (P : ℝ) ∧ (P : ℝ) ≤ y := by
  rw [finsetDef_75, Finset.mem_filter] at h
  refine ⟨h.2, ?_⟩
  have h1 := h.1
  have h2 : (P : ℕ) ∈ Finset.range (⌊y⌋₊ + 1) := Finset.mem_subtype.1 h1
  exact (Nat.le_floor_iff hy).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2))

theorem aux_le_lem_3783 {a T q' u : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hq' : 1 ≤ q') (hu : 1 ≤ u) :
    a * T ≤ a * T * q' * u := by
  have h0 : 0 ≤ a * T := mul_nonneg ha hT
  have h1 : a * T ≤ a * T * q' := le_mul_of_one_le_right h0 hq'
  exact h1.trans (le_mul_of_one_le_right (h0.trans h1) hu)

def aux_sym_6836 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes) (j : ℕ) :
    Finset σ :=
  ch.filter fun α => (pp Q j : ℝ) * T * q' α * u ≤ q α

theorem eq_of_finset_lem_13 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes)
    (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    aux_sym_6836 ch T u q q' (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = aux_sym_6836 ch T u q q' Q j := by
  unfold aux_sym_6836
  rw [aux_eq_lem_4899 Q P hj]

structure aux_sym_8606 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (G : Nat.Primes → Finset σ → Prop)
    (Q : Fin m → Nat.Primes) : Prop where
  inj : Function.Injective Q
  mem : ∀ j, Q j ∈ finsetDef_75 (T / 4) T
  aux_sym_5421 : ∀ j : Fin m, G (Q j) (aux_sym_6836 ch T u q q' Q j)
  ne : ∀ j : Fin m, (aux_sym_6836 ch T u q q' Q j).Nonempty

theorem aux_le_lem_9921 {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (aux_sym_4786 : 0 < T)
    (aux_sym_2708 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u) (hq' : ∀ α, 1 ≤ q' α)
    (h_step_7959 : ∀ α, Real.log (q α) ≤ z) {Q : Fin m → Nat.Primes} (hQ : ∀ j, Q j ∈ finsetDef_75 (T / 4) T)
    {j : ℕ} (hj : j ≤ m) {α : σ} (hα : α ∈ aux_sym_6836 ch T u q q' Q j) :
    (j : ℝ) + Real.log T ≤ z := by
  have hα' := (Finset.mem_filter.1 hα).2
  have hp0 : (0 : ℝ) < pp Q j := by exact_mod_cast aux_lt_lem_950 Q j
  have hle : (pp Q j : ℝ) * T ≤ q α :=
    (aux_le_lem_3783 hp0.le aux_sym_4786.le (by exact_mod_cast hq' α) hu).trans hα'
  have aux_sym_5417 := Real.log_le_log (mul_pos hp0 aux_sym_4786) hle
  rw [Real.log_mul hp0.ne' aux_sym_4786.ne'] at aux_sym_5417
  have hj' := log_le_lem_28 Q (fun i => aux_sym_2708.trans
    (Real.log_le_log (by linarith) (aux_le_lem_1433 aux_sym_4786.le (hQ i)).1)) j hj
  linarith [h_step_7959 α]

theorem log_le_of_finset_lem {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (aux_sym_4786 : 0 ≤ T) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_step_7959 : ∀ α, Real.log (q α) ≤ z) (hz : 0 ≤ z) {Q : Fin m → Nat.Primes}
    (h_step_49029 : ∀ j, ((Q j : ℕ) : ℝ) ≤ T) (aux_sym_8036 : ∀ j : Fin m, (aux_sym_6836 ch T u q q' Q j).Nonempty) :
    Real.log (pp Q m) ≤ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pp, hz]
  · obtain ⟨α, hα⟩ := aux_sym_8036 ⟨m - 1, by omega⟩
    have hα' := (Finset.mem_filter.1 hα).2
    have hsucc := aux_eq_lem_3536 Q (j := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hsucc
    have hp0 : (0 : ℝ) < pp Q (m - 1) := by exact_mod_cast aux_lt_lem_950 Q _
    have hle : (pp Q m : ℝ) ≤ q α := by
      rw [hsucc, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (h_step_49029 _) hp0.le).trans
        ((aux_le_lem_3783 hp0.le aux_sym_4786 (by exact_mod_cast hq' α) hu).trans hα')
    have hpos : (0 : ℝ) < pp Q m := by exact_mod_cast aux_lt_lem_950 Q m
    exact (Real.log_le_log hpos hle).trans (h_step_7959 α)

theorem aux_lem_6996 {σ : Type} (ch : Finset σ) (T u z S : ℝ) (q q' : σ → ℕ)
    (G : Nat.Primes → Finset σ → Prop) (aux_sym_4786 : 0 < T) (aux_sym_2708 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_step_7959 : ∀ α, Real.log (q α) ≤ z) (h_step_3067 : z ≤ S)
    (hS : S * Real.log T ≤ T / 8)
    (h_step_42243 : ∀ E : Finset Nat.Primes, (E.card : ℝ) * Real.log T ≤ T / 8 →
      T / 8 ≤ ∑ P ∈ finsetDef_75 (T / 4) T \ E, Real.log P)
    (hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ finsetDef_75 (T / 4) T →
      T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, G P A) :
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes), aux_sym_8606 ch T u q q' G Q ∧
      ∀ α ∈ ch, ¬ ((pp Q m : ℝ) * T * q' α * u ≤ q α) := by
  classical
  have h_step_48054 : 1 ≤ Real.log T := aux_sym_2708.trans (Real.log_le_log (by linarith) (by linarith))
  let Pm : ℕ → Prop := fun k => ∃ Q : Fin k → Nat.Primes, aux_sym_8606 ch T u q q' G Q
  have aux_sym_7917 : ∀ k, Pm k → k ≤ ⌊z⌋₊ := by
    rintro k ⟨Q, hQ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · obtain ⟨α, hα⟩ := hQ.ne ⟨k - 1, by omega⟩
      have hb := aux_le_lem_9921 aux_sym_4786 aux_sym_2708 hu hq' h_step_7959 hQ.mem (j := k - 1) (by omega) hα
      have hc : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
      exact Nat.le_floor (by linarith)
  have h0 : Pm 0 := ⟨Fin.elim0, ⟨Function.injective_of_subsingleton _, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hspec := Nat.findGreatest_spec (P := Pm) (Nat.zero_le ⌊z⌋₊) h0
  have hgr : ∀ k', Nat.findGreatest Pm ⌊z⌋₊ < k' → k' ≤ ⌊z⌋₊ → ¬ Pm k' :=
    fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest Pm ⌊z⌋₊ = k at hspec hgr
  obtain ⟨Q, hQ⟩ := hspec
  refine ⟨k, Q, hQ, fun α hα hF => ?_⟩
  have h_step_5380 : α ∈ aux_sym_6836 ch T u q q' Q k := Finset.mem_filter.2 ⟨hα, hF⟩
  have hb := aux_le_lem_9921 aux_sym_4786 aux_sym_2708 hu hq' h_step_7959 hQ.mem le_rfl h_step_5380
  have aux_sym_6640 : k + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  apply hgr (k + 1) (Nat.lt_succ_self k) aux_sym_6640
  let E : Finset Nat.Primes := Finset.univ.image Q
  have hE : (E.card : ℝ) * Real.log T ≤ T / 8 := by
    have h1 : (E.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans (by simp)
    calc (E.card : ℝ) * Real.log T ≤ S * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ T / 8 := hS
  obtain ⟨P, hPs, hPG⟩ := hG (aux_sym_6836 ch T u q q' Q k) (finsetDef_75 (T / 4) T \ E) Finset.sdiff_subset
    (h_step_42243 E hE)
  obtain ⟨hP, h_step_36498⟩ := Finset.mem_sdiff.1 hPs
  refine ⟨Fin.snoc (α := fun _ => Nat.Primes) Q P, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩) h_step_36498
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hij⟩) h_step_36498
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hQ.inj hij]
  · intro j
    induction j using Fin.lastCases with
    | last => simpa using hP
    | cast j => simpa using hQ.mem j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.val_last]
      rw [eq_of_finset_lem_13 _ _ _ _ _ _ _ le_rfl]
      exact hPG
    | cast j =>
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [eq_of_finset_lem_13 _ _ _ _ _ _ _ j.2.le]
      exact hQ.aux_sym_5421 j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [eq_of_finset_lem_13 _ _ _ _ _ _ _ le_rfl]
      exact ⟨α, h_step_5380⟩
    | cast j =>
      simp only [Fin.val_castSucc]
      rw [eq_of_finset_lem_13 _ _ _ _ _ _ _ j.2.le]
      exact hQ.ne j

end LogNnrealNs5

end aux_sym_10207
