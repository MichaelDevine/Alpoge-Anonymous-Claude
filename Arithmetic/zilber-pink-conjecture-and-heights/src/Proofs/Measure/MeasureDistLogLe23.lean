module
public import Proofs.Measure.MeasureDistLogLe20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

theorem log_le_lem_155 {S T n AuxStruct50 : ℝ} (hS : 100 ≤ S) (aux_sym_4786 : 0 ≤ T) (hT : T ≤ S ^ 2) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ S)
    (hBs : AuxStruct50 ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ AuxStruct50 + n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have aux_sym_5417 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h3 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ S ^ 3 := by gcongr
  have h4 : S ^ 2 ≤ S ^ 4 := by
    have e : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    rw [e]
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h7 : 10 ^ 6 * S ^ 4 ≤ S ^ 7 := by
    have e : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have aux_sym_5024 : n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h_step_46413) hS0.le
    exact mul_le_mul (by linarith) aux_sym_5417 h_step_46413 (by positivity)
  have h_step_12305 : AuxStruct50 ≤ S ^ 2 := by
    calc AuxStruct50 ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have aux_sym_4200 : S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) = 7 * 10 ^ 4 * S ^ 4 + 14 * 10 ^ 4 * S ^ 2 := by ring
  rw [aux_sym_4200] at aux_sym_5024
  refine ⟨by linarith, by linarith, by linarith⟩

theorem dist_le_lem_199 (P : Nat.Primes) : dist (A.auxDef_6224 P 0) 0 ≤ 0 := by
  show aux_sym_2804 (A.auxDef_6224 P 0) ≤ 0
  rw [aux_sym_279.aux_eq_lem_7953, aux_eq_zero_lem_2150]

theorem dist_log_le_lem_20 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (h_step_9379 : N * δ ≤ 1)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (aux_sym_10464 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ w, IsRat d w (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
      dist w (aux_sym_1256.aux_sym_5842 u j) ≤ j * δ ∧
      ω.AuxNs6603 (j * δ) fun P => dist (A.auxDef_6224 P w) (aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hδ
  have h_step_12408 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 (aux_eq_lem_4943 A)
  have aux_sym_4786 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => h_step_12408 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.aux_sym_256 hA
    · simp [aux_sym_1256.aux_sym_5842]
    · simpa [aux_sym_1256.aux_sym_5842] using
        AuxNs26.aux_lem_2689 ω (Q := fun P => dist (A.auxDef_6224 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 P
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hd, hm⟩ := ih (by omega)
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
    obtain ⟨aux_sym_10652, aux_sym_9572, h_step_45557⟩ := log_le_lem_155 hS aux_sym_4786 aux_sym_10464 (Nat.cast_nonneg j) h_step_47315 hBs
    have h_step_1239 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => h_step_12408 i ((Finset.mem_range.1 hi).trans h_step_29609)
    obtain ⟨w', hw', hd', hm'⟩ := dist_log_le_lem_26 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j h_step_29609]) h_step_45557 (by linarith [hB j h_step_29609]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hw (hu j h_step_29609)
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 ^ 4 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (aux_sym_1256.aux_sym_5842 u (j + 1)) ≤ dist w' (w ⊞₂ u j) + dist (w ⊞₂ u j) (aux_sym_1256.aux_sym_5842 u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist w (aux_sym_1256.aux_sym_5842 u j) + dist (u j) (u j)) := add_le_add hd' (dist_lem_19 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (A.auxDef_6224 P w') (aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) (j + 1))
          ≤ dist (A.auxDef_6224 P w') (A.auxDef_6224 P w ⊞₂ A.auxDef_6224 P (u j)) +
            dist (A.auxDef_6224 P w ⊞₂ A.auxDef_6224 P (u j)) (aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) j ⊞₂ A.auxDef_6224 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (A.auxDef_6224 P w) (aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) j) +
            dist (A.auxDef_6224 P (u j)) (A.auxDef_6224 P (u j))) := add_le_add hP.2.1 (dist_lem_19 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem dist_log_le_lem_40 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → A.M.F} {R B : σ → ℝ} (aux_sym_10464 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ w, IsRat d w ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
        dist w ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.AuxNs6603 (l.length * δ) fun P =>
          dist (A.auxDef_6224 P w) ((l.map fun i => A.auxDef_6224 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hδ
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.aux_sym_256 hA
    · simp
    · simpa using
        AuxNs26.aux_lem_2689 ω (Q := fun P => dist (A.auxDef_6224 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 P
  | cons a l ih =>
    intro hlen h_step_20589 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen h_step_20589 hsum ⊢
    push_cast at hlen h_step_20589 ⊢
    obtain ⟨hua, h_step_30107, h_step_37978⟩ := hl a (List.mem_cons_self ..)
    have h_step_5464 : 0 ≤ R a := hua.range.aux_le_lem_111 (aux_eq_lem_4943 A)
    have hl' : ∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have h_step_48586 : (l.length : ℝ) ≤ S := by linarith
    have h_step_12878 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨w, hw, hd, hm⟩ := ih h_step_48586 h_step_12878 hl' (by linarith)
    have h_step_41444 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.aux_le_lem_111 (aux_eq_lem_4943 A)
    have aux_sym_4786 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨aux_sym_10652, aux_sym_9572, h_step_45557⟩ := log_le_lem_155 hS aux_sym_4786 aux_sym_10464 (Nat.cast_nonneg _) h_step_48586 hBs
    have h_step_31438 : 0 ≤ (l.map R).sum + l.length * δ := hw.range.aux_le_lem_111 (aux_eq_lem_4943 A)
    obtain ⟨w', hw', hd', hm'⟩ := dist_log_le_lem_26 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) h_step_45557
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hw
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 ^ 4 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist w' (u a ⊞₂ w) + dist (u a ⊞₂ w) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist w ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (dist_lem_19 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (A.auxDef_6224 P w') (A.auxDef_6224 P (u a) ⊞₂ (l.map fun i => A.auxDef_6224 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (A.auxDef_6224 P w') (A.auxDef_6224 P (u a) ⊞₂ A.auxDef_6224 P w) +
            dist (A.auxDef_6224 P (u a) ⊞₂ A.auxDef_6224 P w)
              (A.auxDef_6224 P (u a) ⊞₂ (l.map fun i => A.auxDef_6224 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (A.auxDef_6224 P (u a)) (A.auxDef_6224 P (u a)) +
            dist (A.auxDef_6224 P w) ((l.map fun i => A.auxDef_6224 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (dist_lem_19 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem dist_log_le_lem_33 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 2 * 10 ^ 5 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist w (aux_sym_1256.aux_sym_5842 u N) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (A.auxDef_6224 P w) (aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_12408 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 (aux_eq_lem_4943 A)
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
    refine ⟨0, (IsRat.aux_sym_256 hA).mono (by simp; linarith) (by simp), by simp [aux_sym_1256.aux_sym_5842]; linarith, ?_⟩
    exact AuxNs26.AuxNs6603.mono ω
      (AuxNs26.aux_lem_2689 ω (Q := fun P => dist (A.auxDef_6224 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 P) aux_sym_6035.le
      fun P _ h => show dist (A.auxDef_6224 P 0) 0 ≤ δ by linarith
  · have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6804
    have h_step_39059 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   h_step_6398
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ aux_sym_6035.le hδ h_step_7190 hN
    have h_step_31619 : δ / N ≤ 1 := le_trans (div_le_self aux_sym_6035.le (Nat.one_le_cast.2 aux_sym_6804)) hδ₁
    have h_step_9379 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := dist_log_le_lem_20 hA ω hS h_step_39059 h_step_31619 hN (by rw [h_step_9379]; exact hδ₁) hu hR hB
      le_rfl hTS hΛ N le_rfl
    rw [h_step_9379] at hd hm
    refine ⟨w, hw.mono (by rw [h_step_9379]) ?_, hd, hm⟩
    have h_step_1239 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => h_step_12408 i (Finset.mem_range.1 hi)
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ Finset.range N, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ Finset.range N, R i + 1) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_step_7190.le h_step_46413)
    nlinarith

theorem dist_log_le_of_finset_lem (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → A.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, IsRat d (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 2 * 10 ^ 5 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist w (aux_sym_4518 s u) ≤ δ ∧ ω.AuxNs6603 δ fun P => dist (A.auxDef_6224 P w) (aux_sym_4518 s fun i => A.auxDef_6224 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_12408 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.aux_le_lem_111 (aux_eq_lem_4943 A)
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_6398 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have h_step_2664 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hc0 | hc0
  · have aux_sym_7598 : s = ∅ := Finset.card_eq_zero.1 hc0
    subst aux_sym_7598
    refine ⟨0, (IsRat.aux_sym_256 hA).mono (by simp; linarith) (by simp), by simp [aux_sym_1256.aux_sym_4518]; linarith, ?_⟩
    exact AuxNs26.AuxNs6603.mono ω
      (AuxNs26.aux_lem_2689 ω (Q := fun P => dist (A.auxDef_6224 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 P) aux_sym_6035.le
      fun P _ h => by simpa [aux_sym_1256.aux_sym_4518] using h.trans aux_sym_6035.le
  · have h_step_7190 : (0 : ℝ) < s.card := by exact_mod_cast hc0
    have h_step_39059 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := h_step_6398
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ aux_sym_6035.le hδ h_step_7190 hs
    have h_step_31619 : δ / s.card ≤ 1 := le_trans (div_le_self aux_sym_6035.le (Nat.one_le_cast.2 hc0)) hδ₁
    have h_step_9379 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := dist_log_le_lem_40      hA ω (u := u) (R := R) (B := B) hS h_step_39059 h_step_31619 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, h_step_9379]; exact hδ₁) hl (by rw [h_step_2664])
    rw [hlen, h_step_9379, h_step_2664, hsB] at hw
    rw [hlen, h_step_9379] at hd hm
    refine ⟨w, hw.mono le_rfl ?_, hd, hm⟩
    have h_step_1239 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg h_step_12408
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ s, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ s, R i + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_step_7190.le h_step_46413)
    nlinarith

theorem dist_log_le_lem_3 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℝ} (hu : ∀ i < N, IsRat d (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 2 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧ dist w (aux_sym_1256.aux_sym_1581 u N) ≤ δ ∧
      ω.AuxNs6603 δ fun P => dist (A.auxDef_6224 P w) (aux_sym_1256.aux_sym_1581 (fun i => A.auxDef_6224 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have h_step_12408 : 0 ≤ R := (hu 0 hN₀).range.aux_le_lem_111 (aux_eq_lem_4943 A)
  obtain ⟨w, hw, hd, hm⟩ := dist_log_le_lem_33 hA ω (R := fun _ => R) (B := fun _ => B) hS hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc, NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • w, (hw.smul hA c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self aux_sym_6035.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 2 * 10 ^ 5 * N * (N * R + 1) * Real.log S) =
        B + 2 * 10 ^ 5 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * Real.log S)
    nlinarith
  · show dist (c • w) (c • aux_sym_1256.aux_sym_5842 u N) ≤ δ
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    nlinarith [dist_nonneg (x := w) (y := aux_sym_1256.aux_sym_5842 u N)]
  · refine AuxNs26.AuxNs6603.mono ω hm le_rfl fun P _ hP => ?_
    show dist (A.auxDef_6224 P (c • w)) (c • aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) N) ≤ δ
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
    nlinarith [dist_nonneg (x := A.auxDef_6224 P w) (y := aux_sym_1256.aux_sym_5842 (fun i => A.auxDef_6224 P (u i)) N)]

end aux_sym_9833
