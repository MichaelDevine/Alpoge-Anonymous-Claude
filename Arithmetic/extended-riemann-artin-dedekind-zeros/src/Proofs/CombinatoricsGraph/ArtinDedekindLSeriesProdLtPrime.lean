module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CombinatoricsGraphNs358

variable {m : ℕ}

def pp (Q : Fin m → Nat.Primes) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < j), (Q i : ℕ)

theorem prod_lt_of_prime_lem (Q : Fin m → Nat.Primes) (j : Fin m) :
    ∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) = pp Q j := by
  unfold pp
  congr 1

theorem prime_le_lem_76 (Q : Fin m → Nat.Primes) (j : ℕ) : 0 < pp Q j :=
  Finset.prod_pos fun i _ => (Q i).2.pos

theorem prime_le_lem_50 (Q : Fin m → Nat.Primes) {i j : ℕ} (h : i ≤ j) : pp Q i ≤ pp Q j := by
  unfold pp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k _ _
    exact (Q k).2.one_lt.le

theorem combinatorics_graph_eq_of_prime_lem_14 (Q : Fin m → Nat.Primes) {j : ℕ} (hj : j < m) :
    pp Q (j + 1) = pp Q j * (Q ⟨j, hj⟩ : ℕ) := by
  unfold pp
  have h := Finset.prod_insert (f := fun i : Fin m => (Q i : ℕ))
    (s := Finset.univ.filter (fun i : Fin m => (i : ℕ) < j)) (a := ⟨j, hj⟩) (by simp)
  rw [mul_comm, ← h]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem prime_prod_le_lem_6 (Q : Fin m → Nat.Primes) : pp Q m = ∏ i, (Q i : ℕ) := by
  unfold pp
  congr 1
  ext i
  simp

theorem combinatorics_graph_prop_of_prime_lem_12 (Q : Fin m → Nat.Primes) (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    pp (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = pp Q j := by
  have hj' : ¬ m < j := not_lt.2 hj
  simp only [pp, Finset.prod_filter, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc,
    Fin.val_last, hj', ↓reduceIte, mul_one]

theorem log_le_of_prime_lem (Q : Fin m → Nat.Primes) (hQ : ∀ i, 1 ≤ Real.log ((Q i : ℕ) : ℝ)) :
    ∀ j ≤ m, (j : ℝ) ≤ Real.log (pp Q j) := by
  intro j
  induction j with
  | zero => intro _; simp [pp]
  | succ j ih =>
    intro hj
    have hlt : j < m := hj
    rw [combinatorics_graph_eq_of_prime_lem_14 Q hlt, Nat.cast_mul, Real.log_mul (by exact_mod_cast (prime_le_lem_76 Q j).ne')
      (by exact_mod_cast (Q ⟨j, hlt⟩).2.pos.ne'), Nat.cast_succ]
    linarith [ih hlt.le, hQ ⟨j, hlt⟩]

theorem combinatorics_graph_le_of_prime_lem_8 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (h : P ∈ IsPrimeLePred18 x y) :
    x ≤ (P : ℝ) ∧ (P : ℝ) ≤ y := by
  rw [IsPrimeLePred18, Finset.mem_filter] at h
  refine ⟨h.2, ?_⟩
  have h1 := h.1
  have h2 : (P : ℕ) ∈ Finset.range (⌊y⌋₊ + 1) := Finset.mem_subtype.1 h1
  exact (Nat.le_floor_iff hy).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2))

theorem combinatorics_graph_le_lem_1086 {a T q' u : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (hq' : 1 ≤ q') (hu : 1 ≤ u) :
    a * T ≤ a * T * q' * u := by
  have h0 : 0 ≤ a * T := mul_nonneg ha hT
  have h1 : a * T ≤ a * T * q' := le_mul_of_one_le_right h0 hq'
  exact h1.trans (le_mul_of_one_le_right (h0.trans h1) hu)

def primeDef_170 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes) (j : ℕ) :
    Finset σ :=
  ch.filter fun α => (pp Q j : ℝ) * T * q' α * u ≤ q α

theorem combinatorics_graph_prop_of_prime_lem_2 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (Q : Fin m → Nat.Primes)
    (P : Nat.Primes) {j : ℕ} (hj : j ≤ m) :
    primeDef_170 ch T u q q' (Fin.snoc (α := fun _ => Nat.Primes) Q P) j = primeDef_170 ch T u q q' Q j := by
  unfold primeDef_170
  rw [combinatorics_graph_prop_of_prime_lem_12 Q P hj]

structure CoreArithmeticNs3170 {σ : Type} (ch : Finset σ) (T u : ℝ) (q q' : σ → ℕ) (G : Nat.Primes → Finset σ → Prop)
    (Q : Fin m → Nat.Primes) : Prop where
  inj : Function.Injective Q
  mem : ∀ j, Q j ∈ IsPrimeLePred18 (T / 4) T
  wittSubspaceDef_534 : ∀ j : Fin m, G (Q j) (primeDef_170 ch T u q q' Q j)
  ne : ∀ j : Fin m, (primeDef_170 ch T u q q' Q j).Nonempty

theorem abs_le_lem_2282 {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (val_fld_2864 : 0 < T)
    (val_fld_1524 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u) (hq' : ∀ α, 1 ≤ q' α)
    (h_log_hyp_70 : ∀ α, Real.log (q α) ≤ z) {Q : Fin m → Nat.Primes} (hQ : ∀ j, Q j ∈ IsPrimeLePred18 (T / 4) T)
    {j : ℕ} (hj : j ≤ m) {α : σ} (hα : α ∈ primeDef_170 ch T u q q' Q j) :
    (j : ℝ) + Real.log T ≤ z := by
  have hα' := (Finset.mem_filter.1 hα).2
  have hp0 : (0 : ℝ) < pp Q j := by exact_mod_cast prime_le_lem_76 Q j
  have hle : (pp Q j : ℝ) * T ≤ q α :=
    (combinatorics_graph_le_lem_1086 hp0.le val_fld_2864.le (by exact_mod_cast hq' α) hu).trans hα'
  have diff_on_diff_exists_lem_8 := Real.log_le_log (mul_pos hp0 val_fld_2864) hle
  rw [Real.log_mul hp0.ne' val_fld_2864.ne'] at diff_on_diff_exists_lem_8
  have hj' := log_le_of_prime_lem Q (fun i => val_fld_1524.trans
    (Real.log_le_log (by linarith) (combinatorics_graph_le_of_prime_lem_8 val_fld_2864.le (hQ i)).1)) j hj
  linarith [h_log_hyp_70 α]

theorem log_le_of_prime_lem_4 {σ : Type} {ch : Finset σ} {T u z : ℝ} {q q' : σ → ℕ} (val_fld_2864 : 0 ≤ T) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_log_hyp_70 : ∀ α, Real.log (q α) ≤ z) (hz : 0 ≤ z) {Q : Fin m → Nat.Primes}
    (h_step_hyp_55370 : ∀ j, ((Q j : ℕ) : ℝ) ≤ T) (coeff_ne_zero_of_val_lem : ∀ j : Fin m, (primeDef_170 ch T u q q' Q j).Nonempty) :
    Real.log (pp Q m) ≤ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pp, hz]
  · obtain ⟨α, hα⟩ := coeff_ne_zero_of_val_lem ⟨m - 1, by omega⟩
    have hα' := (Finset.mem_filter.1 hα).2
    have hsucc := combinatorics_graph_eq_of_prime_lem_14 Q (j := m - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at hsucc
    have hp0 : (0 : ℝ) < pp Q (m - 1) := by exact_mod_cast prime_le_lem_76 Q _
    have hle : (pp Q m : ℝ) ≤ q α := by
      rw [hsucc, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (h_step_hyp_55370 _) hp0.le).trans
        ((combinatorics_graph_le_lem_1086 hp0.le val_fld_2864 (by exact_mod_cast hq' α) hu).trans hα')
    have hpos : (0 : ℝ) < pp Q m := by exact_mod_cast prime_le_lem_76 Q m
    exact (Real.log_le_log hpos hle).trans (h_log_hyp_70 α)

theorem core_arithmetic_exists_lem_312 {σ : Type} (ch : Finset σ) (T u z S : ℝ) (q q' : σ → ℕ)
    (G : Nat.Primes → Finset σ → Prop) (val_fld_2864 : 0 < T) (val_fld_1524 : 1 ≤ Real.log (T / 4)) (hu : 1 ≤ u)
    (hq' : ∀ α, 1 ≤ q' α) (h_log_hyp_70 : ∀ α, Real.log (q α) ≤ z) (h_step_hyp_3496 : z ≤ S)
    (hS : S * Real.log T ≤ T / 8)
    (h_sum_hyp_258 : ∀ E : Finset Nat.Primes, (E.card : ℝ) * Real.log T ≤ T / 8 →
      T / 8 ≤ ∑ P ∈ IsPrimeLePred18 (T / 4) T \ E, Real.log P)
    (hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ IsPrimeLePred18 (T / 4) T →
      T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, G P A) :
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes), CoreArithmeticNs3170 ch T u q q' G Q ∧
      ∀ α ∈ ch, ¬ ((pp Q m : ℝ) * T * q' α * u ≤ q α) := by
  classical
  have h_log_hyp_492 : 1 ≤ Real.log T := val_fld_1524.trans (Real.log_le_log (by linarith) (by linarith))
  let Pm : ℕ → Prop := fun k => ∃ Q : Fin k → Nat.Primes, CoreArithmeticNs3170 ch T u q q' G Q
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ k, Pm k → k ≤ ⌊z⌋₊ := by
    rintro k ⟨Q, hQ⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le _
    · obtain ⟨α, hα⟩ := hQ.ne ⟨k - 1, by omega⟩
      have hb := abs_le_lem_2282 val_fld_2864 val_fld_1524 hu hq' h_log_hyp_70 hQ.mem (j := k - 1) (by omega) hα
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
  have h_norm_le_hyp_12 : α ∈ primeDef_170 ch T u q q' Q k := Finset.mem_filter.2 ⟨hα, hF⟩
  have hb := abs_le_lem_2282 val_fld_2864 val_fld_1524 hu hq' h_log_hyp_70 hQ.mem le_rfl h_norm_le_hyp_12
  have schemes_curves_mem_lem_272 : k + 1 ≤ ⌊z⌋₊ := Nat.le_floor (by push_cast; linarith)
  apply hgr (k + 1) (Nat.lt_succ_self k) schemes_curves_mem_lem_272
  let E : Finset Nat.Primes := Finset.univ.image Q
  have hE : (E.card : ℝ) * Real.log T ≤ T / 8 := by
    have h1 : (E.card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans (by simp)
    calc (E.card : ℝ) * Real.log T ≤ S * Real.log T :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ T / 8 := hS
  obtain ⟨P, hPs, hPG⟩ := hG (primeDef_170 ch T u q q' Q k) (IsPrimeLePred18 (T / 4) T \ E) Finset.sdiff_subset
    (h_sum_hyp_258 E hE)
  obtain ⟨hP, h_ne_zero_hyp_1314⟩ := Finset.mem_sdiff.1 hPs
  refine ⟨Fin.snoc (α := fun _ => Nat.Primes) Q P, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩) h_ne_zero_hyp_1314
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hij⟩) h_ne_zero_hyp_1314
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
      rw [combinatorics_graph_prop_of_prime_lem_2 _ _ _ _ _ _ _ le_rfl]
      exact hPG
    | cast j =>
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [combinatorics_graph_prop_of_prime_lem_2 _ _ _ _ _ _ _ j.2.le]
      exact hQ.wittSubspaceDef_534 j
  · intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [combinatorics_graph_prop_of_prime_lem_2 _ _ _ _ _ _ _ le_rfl]
      exact ⟨α, h_norm_le_hyp_12⟩
    | cast j =>
      simp only [Fin.val_castSucc]
      rw [combinatorics_graph_prop_of_prime_lem_2 _ _ _ _ _ _ _ j.2.le]
      exact hQ.ne j

end CombinatoricsGraphNs358

end ArtinDedekindLSeries
