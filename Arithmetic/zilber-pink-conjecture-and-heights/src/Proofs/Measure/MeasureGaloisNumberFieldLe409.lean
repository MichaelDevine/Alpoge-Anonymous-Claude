module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureGaloisNumberFieldLe312
public import Proofs.Ideal.IdealRingHomNnrealEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_155 {c S T n AuxStruct50 : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (hc : c ≤ S) (aux_sym_4786 : 0 ≤ T) (hT : T ≤ S ^ 2)
    (aux_sym_1930 : 0 ≤ n) (hn : n ≤ S) (hBs : AuxStruct50 ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ AuxStruct50 + n * (70 * c * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have aux_sym_5417 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h_step_24191 : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_step_18467 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h5 : 0 ≤ S ^ 5 := by positivity
  have h7 : 10 ^ 4 * S ^ 5 ≤ S ^ 7 := by
    rw [show S ^ 7 = S ^ 2 * S ^ 5 by ring]
    exact mul_le_mul_of_nonneg_right h2 h5
  have hK0 : 0 ≤ 70 * c * (T + 2) * Real.log S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) h_step_46413
  have aux_sym_5024 : n * (70 * c * (T + 2) * Real.log S) ≤ S * (70 * S * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ hK0 hS0.le
    exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)) aux_sym_5417 h_step_46413
      (by positivity)
  have h_step_12305 : AuxStruct50 ≤ S ^ 2 := by
    calc AuxStruct50 ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have aux_sym_4200 : S * (70 * S * (S ^ 2 + 2) * S) = 70 * S ^ 5 + 140 * S ^ 3 := by ring
  rw [aux_sym_4200] at aux_sym_5024
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem aux_le_lem_3472 (w : AuxNs1686 L) : 0 ≤ w.aux_sym_9065 :=
  le_trans (Nat.cast_nonneg _) w.fld_2853.aux_sym_2988

private theorem eq_of_nnreal_lem_72 (w : AuxNs1686 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.aux_sym_27 P (c • y) = c • w.aux_sym_27 P y := by
  unfold AuxNs1686.aux_sym_27
  split_ifs with hP
  · exact aux_sym_5890.eq_of_nnreal_lem_449 _ c y
  · first
    | exact (aux_sym_10020.eq_zero_of_nnreal_lem c).symm
    | exact (_root_.eq_zero_of_nnreal_lem c).symm

theorem dist_le_lem_199 (w : AuxNs1686 L) (P : Nat.Primes) : dist (w.aux_sym_27 P 0) 0 ≤ 0 := by
  unfold AuxNs1686.aux_sym_27
  split_ifs with hP
  · show aux_sym_2804 (w.auxDef_6224 _ 0) ≤ 0
    rw [(AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 _ 0).2, aux_eq_zero_lem_2150]
  · simp

theorem dist_log_le_lem_20 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ T : ℝ} (hS : 100 ≤ S)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (h_step_9379 : N * δ ≤ 1)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (aux_sym_10464 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ y, w.IsRat y (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (70 * w.aux_sym_9065 * (T + 2) * Real.log S)) ∧
      dist y (aux_sym_1256.aux_sym_5842 u j) ≤ j * δ ∧
      ω.AuxNs6603 (j * δ) fun P => dist (w.aux_sym_27 P y) (aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := aux_le_lem_3472 w
  have h_step_12408 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 w.W.mass
  have aux_sym_4786 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => h_step_12408 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.aux_sym_256 (h := w.toExt)
    · simp [aux_sym_1256.aux_sym_5842]
    · simpa [aux_sym_1256.aux_sym_5842] using
        AuxNs26.aux_lem_2689 ω (Q := fun P => dist (w.aux_sym_27 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 w P
  | succ j ih =>
    intro hj
    obtain ⟨v, aux_sym_6589, hd, hm⟩ := ih (by omega)
    have h_step_29609 : j < N := by omega
    have h_step_47315 : (j : ℝ) ≤ S := le_trans (by exact_mod_cast h_step_29609.le) hN
    have h_step_47704 : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) aux_sym_6035) h_step_9379
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => h_step_12408 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have h_step_31827 := h_step_12408 j h_step_29609
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans h_step_29609)
      simpa using this
    obtain ⟨aux_sym_10652, aux_sym_9572, h_step_45557⟩ := log_le_lem_155 hS hc0 hc aux_sym_4786 aux_sym_10464 (Nat.cast_nonneg j) h_step_47315 hBs
    have h_step_1239 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => h_step_12408 i ((Finset.mem_range.1 hi).trans h_step_29609)
    obtain ⟨v', hv', hd', hm'⟩ := dist_log_le_lem_26 w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (70 * w.aux_sym_9065 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j h_step_29609]) h_step_45557 (by linarith [hB j h_step_29609]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      aux_sym_6589 (hu j h_step_29609)
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 * w.aux_sym_9065 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          70 * w.aux_sym_9065 * (T + 2) * Real.log S := by
        calc 10 * w.aux_sym_9065 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S)
            = (70 * w.aux_sym_9065 * Real.log S) * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) := by ring
          _ ≤ (70 * w.aux_sym_9065 * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) h_step_46413)
          _ = 70 * w.aux_sym_9065 * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (aux_sym_1256.aux_sym_5842 u (j + 1)) ≤ dist v' (v ⊞₂ u j) + dist (v ⊞₂ u j) (aux_sym_1256.aux_sym_5842 u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist v (aux_sym_1256.aux_sym_5842 u j) + dist (u j) (u j)) := add_le_add hd' (dist_lem_19 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (w.aux_sym_27 P v') (aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) (j + 1))
          ≤ dist (w.aux_sym_27 P v') (w.aux_sym_27 P v ⊞₂ w.aux_sym_27 P (u j)) +
            dist (w.aux_sym_27 P v ⊞₂ w.aux_sym_27 P (u j)) (aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) j ⊞₂ w.aux_sym_27 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (w.aux_sym_27 P v) (aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) j) +
            dist (w.aux_sym_27 P (u j)) (w.aux_sym_27 P (u j))) := add_le_add hP.2.1 (dist_lem_19 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem dist_log_le_lem_40 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ T : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → w.W.M.F} {R B : σ → ℝ} (aux_sym_10464 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ y, w.IsRat y ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (70 * w.aux_sym_9065 * (T + 2) * Real.log S)) ∧
        dist y ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.AuxNs6603 (l.length * δ) fun P =>
          dist (w.aux_sym_27 P y) ((l.map fun i => w.aux_sym_27 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hδ
  have hc0 := aux_le_lem_3472 w
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using Ext.IsRat.aux_sym_256 (h := w.toExt)
    · simp
    · simpa using
        AuxNs26.aux_lem_2689 ω (Q := fun P => dist (w.aux_sym_27 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 w P
  | cons a l ih =>
    intro hlen h_step_20589 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen h_step_20589 hsum ⊢
    push_cast at hlen h_step_20589 ⊢
    obtain ⟨hua, h_step_30107, h_step_37978⟩ := hl a (List.mem_cons_self ..)
    have h_step_5464 : 0 ≤ R a := hua.range.aux_le_lem_111 w.W.mass
    have hl' : ∀ i ∈ l, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have h_step_48586 : (l.length : ℝ) ≤ S := by linarith
    have h_step_12878 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨v, aux_sym_6589, hd, hm⟩ := ih h_step_48586 h_step_12878 hl' (by linarith)
    have h_step_41444 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.aux_le_lem_111 w.W.mass
    have aux_sym_4786 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨aux_sym_10652, aux_sym_9572, h_step_45557⟩ := log_le_lem_155 hS hc0 hc aux_sym_4786 aux_sym_10464 (Nat.cast_nonneg _) h_step_48586 hBs
    have h_step_15355 : 0 ≤ (l.map R).sum + l.length * δ := aux_sym_6589.range.aux_le_lem_111 w.W.mass
    obtain ⟨v', hv', hd', hm'⟩ := dist_log_le_lem_26 w ω hω (S := S ^ 7) (δ := δ) (by linarith) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (70 * w.aux_sym_9065 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) h_step_45557
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua aux_sym_6589
    refine ⟨v', hv'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 * w.aux_sym_9065 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          70 * w.aux_sym_9065 * (T + 2) * Real.log S := by
        calc 10 * w.aux_sym_9065 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S)
            = (70 * w.aux_sym_9065 * Real.log S) * (R a + ((l.map R).sum + l.length * δ) + 1) := by ring
          _ ≤ (70 * w.aux_sym_9065 * Real.log S) * (T + 2) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (mul_nonneg (by norm_num) hc0) h_step_46413)
          _ = 70 * w.aux_sym_9065 * (T + 2) * Real.log S := by ring
      linarith
    · calc dist v' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist v' (u a ⊞₂ v) + dist (u a ⊞₂ v) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist v ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_lem_19 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (w.aux_sym_27 P v') (w.aux_sym_27 P (u a) ⊞₂ (l.map fun i => w.aux_sym_27 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (w.aux_sym_27 P v') (w.aux_sym_27 P (u a) ⊞₂ w.aux_sym_27 P v) +
            dist (w.aux_sym_27 P (u a) ⊞₂ w.aux_sym_27 P v)
              (w.aux_sym_27 P (u a) ⊞₂ (l.map fun i => w.aux_sym_27 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.aux_sym_27 P (u a)) (w.aux_sym_27 P (u a)) +
            dist (w.aux_sym_27 P v) ((l.map fun i => w.aux_sym_27 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_lem_19 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem dist_log_le_lem_33 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, w.IsRat (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 200 * w.aux_sym_9065 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist y (aux_sym_1256.aux_sym_5842 u N) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P y) (aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := aux_le_lem_3472 w
  have h_step_12408 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 w.W.mass
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_6398 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with aux_sym_6804 | aux_sym_6804
  · subst aux_sym_6804
    refine ⟨0, (Ext.IsRat.aux_sym_256 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [aux_sym_1256.aux_sym_5842]; linarith, ?_⟩
    exact AuxNs26.AuxNs6603.mono ω
      (AuxNs26.aux_lem_2689 ω (Q := fun P => dist (w.aux_sym_27 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 w P) aux_sym_6035.le
      fun P _ h => show dist (w.aux_sym_27 P 0) 0 ≤ δ by linarith
  · have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6804
    have h_step_39059 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   h_step_6398
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ aux_sym_6035.le hδ h_step_7190 hN
    have h_step_31619 : δ / N ≤ 1 := le_trans (div_le_self aux_sym_6035.le (Nat.one_le_cast.2 aux_sym_6804)) hδ₁
    have h_step_9379 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨v, aux_sym_6589, hd, hm⟩ := dist_log_le_lem_20 w ω hω hS hc h_step_39059 h_step_31619 hN (by rw [h_step_9379]; exact hδ₁) hu hR
      hB le_rfl hTS hΛ N le_rfl
    rw [h_step_9379] at hd hm
    refine ⟨v, aux_sym_6589.mono (by rw [h_step_9379]) ?_, hd, hm⟩
    have h_step_1239 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => h_step_12408 i (Finset.mem_range.1 hi)
    have h1 : 70 * w.aux_sym_9065 * (∑ i ∈ Finset.range N, R i + 2) ≤ 200 * w.aux_sym_9065 * (∑ i ∈ Finset.range N, R i + 1) := by
      nlinarith [mul_nonneg hc0 h_step_1239]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_step_7190.le h_step_46413)
    nlinarith

theorem dist_log_le_of_finset_lem (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → w.W.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, w.IsRat (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 200 * w.aux_sym_9065 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist y (aux_sym_4518 s u) ≤ δ ∧ ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P y) (aux_sym_4518 s fun i => w.aux_sym_27 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc0 := aux_le_lem_3472 w
  have h_step_12408 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 w.W.mass
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_6398 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, w.IsRat (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have h_step_2664 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs0
  · have aux_sym_7598 : s = ∅ := Finset.card_eq_zero.1 hs0
    subst aux_sym_7598
    refine ⟨0, (Ext.IsRat.aux_sym_256 (h := w.toExt)).mono (by simp; linarith) (by simp),
      by simp [aux_sym_1256.aux_sym_4518]; linarith, ?_⟩
    exact AuxNs26.AuxNs6603.mono ω
      (AuxNs26.aux_lem_2689 ω (Q := fun P => dist (w.aux_sym_27 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 w P) aux_sym_6035.le
      fun P _ h => by simpa [aux_sym_1256.aux_sym_4518] using h.trans aux_sym_6035.le
  · have h_step_7190 : (0 : ℝ) < s.card := by exact_mod_cast hs0
    have h_step_39059 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := h_step_6398
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ aux_sym_6035.le hδ h_step_7190 hs
    have h_step_31619 : δ / s.card ≤ 1 := le_trans (div_le_self aux_sym_6035.le (Nat.one_le_cast.2 hs0)) hδ₁
    have h_step_9379 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨v, aux_sym_6589, hd, hm⟩ := dist_log_le_lem_40 w ω hω (u := u) (R := R) (B := B) hS hc h_step_39059 h_step_31619 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, h_step_9379]; exact hδ₁) hl (by rw [h_step_2664])
    rw [hlen, h_step_9379, h_step_2664, hsB] at aux_sym_6589
    rw [hlen, h_step_9379] at hd hm
    refine ⟨v, aux_sym_6589.mono le_rfl ?_, hd, hm⟩
    have h_step_1239 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg h_step_12408
    have h1 : 70 * w.aux_sym_9065 * (∑ i ∈ s, R i + 2) ≤ 200 * w.aux_sym_9065 * (∑ i ∈ s, R i + 1) := by
      nlinarith [mul_nonneg hc0 h_step_1239]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_step_7190.le h_step_46413)
    nlinarith

theorem dist_log_le_lem_3 (w : AuxNs1686 L) (ω : AuxNs26) (hω : w.AuxStruct101 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → w.W.M.F} {R B : ℝ} (hu : ∀ i < N, w.IsRat (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ y, w.IsRat y (R + δ) (B + 200 * w.aux_sym_9065 * N * (R + 1) * Real.log S) ∧ dist y (aux_sym_1256.aux_sym_1581 u N) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P y) (aux_sym_1256.aux_sym_1581 (fun i => w.aux_sym_27 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hc0 := aux_le_lem_3472 w
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have h_step_12408 : 0 ≤ R := (hu 0 hN₀).range.aux_le_lem_111 w.W.mass
  obtain ⟨v, aux_sym_6589, hd, hm⟩ := dist_log_le_lem_33 w ω hω (R := fun _ => R) (B := fun _ => B) hS hc hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at aux_sym_6589
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc'
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc', NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have h_step_37600 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • v, (aux_sym_6589.smul c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self aux_sym_6035.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 200 * w.aux_sym_9065 * N * (N * R + 1) * Real.log S) =
        B + 200 * w.aux_sym_9065 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 200 * w.aux_sym_9065 * Real.log S)
    nlinarith
  · show dist (c • v) (c • aux_sym_1256.aux_sym_5842 u N) ≤ δ
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    nlinarith [dist_nonneg (x := v) (y := aux_sym_1256.aux_sym_5842 u N)]
  · refine AuxNs26.AuxNs6603.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.aux_sym_27 P (c • v)) (c • aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) N) ≤ δ
    rw [eq_of_nnreal_lem_72, aux_sym_10020.dist_eq_of_nnreal_lem]
    nlinarith [dist_nonneg (x := w.aux_sym_27 P v) (y := aux_sym_1256.aux_sym_5842 (fun i => w.aux_sym_27 P (u i)) N)]

end aux_sym_9833.Field.AuxNs305
