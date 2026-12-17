module

public import Proofs.Integration.IntegralPrimeExp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Proofs.Measure.MeasurableMeasureIntegralEq36

@[expose] public section

noncomputable section

open scoped BigOperators

namespace aux_sym_10207

open MeasurableMeasureNs16

variable {G : Type*} [Group G] [Fintype G]

def aux_sym_287 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def logDef_82 (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def auxDef_2439 (η' L : ℝ) : ℕ := ⌈L / (η' * logDef_82 η')⌉₊ + 1

def aux_sym_4541 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) = i then aux_sym_287 η' L n F τ u else 0

private theorem aux_le_lem_9128 {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    aux_sym_287 η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [aux_sym_287, aux_eq_lem_4776 hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem aux_le_lem_9118 (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ aux_sym_287 η' L n F τ u := by
  simp only [aux_sym_287]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem aux_le_lem_3155 (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : aux_sym_287 η' L n F τ u ≤ n := by
  simp only [aux_sym_287]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem aux_eq_zero_lem_1550 (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : aux_sym_287 η' L n F τ u = 0 := by
  simp only [aux_sym_287]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := aux_le_lem_1587 hη u
  rcases hu with hu | hu <;> linarith

theorem aux_lem_8756 (hη : 0 < η') (τ : G) : auxDef_6286 η' (aux_sym_287 η' L n F τ) := by
  intro u
  simp only [aux_sym_287, aux_eq_lem_287 hη]

theorem aux_eq_lem_7814 (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (h_step_45346 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, aux_sym_287 η' L n F τ u = m := by
  simp only [aux_sym_287]
  split_ifs
  · obtain ⟨m1, hm1⟩ := h_step_45346 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨aux_sym_1112, aux_sym_3668⟩ := h_step_45346 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (aux_sym_1112 : ℝ) ≤ n := by rw [← aux_sym_3668]; exact hFn τ _
    have hmax : max m1 aux_sym_1112 ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 aux_sym_1112, ?_⟩
    rw [hm1, aux_sym_3668, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem aux_le_lem_5305 (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + aux_sym_287 η' L n F τ (u + L) ≤ n := by
  simp only [aux_sym_287]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := aux_le_lem_1587 hη (u + L)
    have hs := aux_sym_2292 hη (h_step_41998 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem integral_le_lem_14 (hη : 0 < η') (hl : 0 ≤ l) (h_step_40477 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ))
    (aux_sym_5952 : ∀ τ, aux_sym_9103 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, aux_sym_287 η' L n F τ u := by
  have h_step_41477 := aux_sym_5952 τ
  unfold aux_sym_9103 at h_step_41477
  obtain ⟨aux_sym_5196, h_step_28428⟩ : ∃ aux_sym_5196 : Finset ℤ, aux_sym_5196 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_step_28428] at h_step_41477
  obtain ⟨B, h_step_18648⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (aux_sym_5196.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ aux_sym_5196.card + 2 := by
      rw [h_step_18648]
      exact card_le_lem_418 _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have h_step_6425 : Measurable (F τ) := measurable_lem_113 (h_step_41998 τ)
  have h_step_54417 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    measure_of_measurable_lem_5 (h_step_6425.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    measure_of_measurable_lem_5 (measurable_lem_113 (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [aux_eq_lem_287 hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have aux_sym_6129 : IntervalIntegrable (aux_sym_287 η' L n F τ) MeasureTheory.volume L (2 * L) :=
    measure_of_measurable_lem_5 (measurable_lem_113 (aux_lem_8756 hη τ)) n
      (fun u => by rw [abs_of_nonneg (aux_le_lem_9118 hFn τ u)]; exact aux_le_lem_3155 hF0 τ u) _ _
  have aux_sym_2202 : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ aux_sym_287 η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), aux_le_lem_9118 (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [h_step_18648] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨aux_sym_6640, aux_sym_969, aux_sym_9068⟩ := hk
      obtain ⟨c1, c2⟩ := aux_le_lem_1587 hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨h_step_33612, aux_sym_8977⟩ := aux_le_lem_2216 hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra aux_sym_8036
        refine aux_sym_9068 (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [h_step_28428]
        exact finset_ne_lem hη hFs τ (aux_ne_lem_231 hη (h_step_41998 τ) L _ aux_sym_8036)
      simp only [aux_sym_287]
      rw [if_pos ⟨h_step_33612, aux_sym_8977⟩]
      rcases aux_sym_2292 hη (h_step_41998 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have h_step_54988 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have h_step_54988 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub h_step_54417).sub (ib.const_mul (n : ℝ))) aux_sym_6129 aux_sym_2202
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub h_step_54417) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const h_step_54417, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    integral_eq_lem_89 (h_step_41998 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) h_step_40477
  have h_step_41791 := integral_card_le_of_finset_lem hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left h_step_41791 hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem integral_card_le_lem_4 (hη : 0 < η') (hl : 0 ≤ l) (h_step_40477 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ))
    (aux_sym_5952 : ∀ τ, aux_sym_9103 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - aux_sym_127 l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, aux_sym_287 η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    integral_le_lem_14 hη hl h_step_40477 hF0 hFn hFs h_step_41998 aux_sym_5952 τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold aux_sym_127
  linarith

theorem aux_le_lem_6895 (hη : 0 < η') (hl : 0 ≤ l) (h_step_40477 : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ)) (aux_sym_5952 : ∀ τ, aux_sym_9103 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    aux_sym_9103 η' (aux_sym_287 η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have h_step_41477 := aux_sym_5952 τ
  unfold aux_sym_9103 at h_step_41477 ⊢
  obtain ⟨aux_sym_5196, h_step_28428⟩ : ∃ aux_sym_5196 : Finset ℤ, aux_sym_5196 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_step_28428] at h_step_41477
  refine (Finset.card_le_card (t := aux_sym_5196.image (· - ⌊-L / η'⌋) ∪ aux_sym_5196.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := aux_le_lem_9128 (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [aux_le_lem_9128 hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := aux_ne_lem_231 hη (h_step_41998 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [h_step_28428]; exact finset_ne_lem hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [h_step_28428]; exact finset_ne_lem hη hFs τ (aux_ne_lem_231 hη (h_step_41998 τ) L k hAB), by ring⟩)
    · have := aux_eq_lem_8047 hη h1 h2
      right; right; omega
    · have := aux_eq_lem_13163 hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (aux_sym_5196.image (· - ⌊-L / η'⌋) ∪ aux_sym_5196.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (aux_sym_5196.image (· - ⌊-L / η'⌋)) (aux_sym_5196.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := aux_sym_5196) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := aux_sym_5196) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem log_le_lem_461 {η' : ℝ} (hη : 0 < η') (h_step_21851 : η' ≤ 1 / 10) :
    0 < logDef_82 η' ∧ η' * logDef_82 η' ≤ Real.log 2 := by
  have aux_sym_5417 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (logDef_82 η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (logDef_82 η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem aux_le_lem_7306 {η' L : ℝ} (hη : 0 < η') (h_step_21851 : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (auxDef_2439 η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := log_le_lem_461 hη h_step_21851
  have aux_sym_5417 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (logDef_82 η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_step_980 : (59 : ℝ) / 100 ≤ η' * logDef_82 η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * logDef_82 η'))
  have hq : L / (η' * logDef_82 η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) h_step_980
  unfold auxDef_2439
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section complexDef_540

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem finset_sum_eq_lem_131 (hη : 0 < η') (h_step_21851 : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (auxDef_2439 η' L), aux_sym_4541 η' L n F i τ u = aux_sym_287 η' L n F τ u := by
  by_cases hp : aux_sym_287 η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold aux_sym_4541
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := log_le_lem_461 hη h_step_21851
    have aux_sym_7472 : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [aux_sym_287]; rw [if_neg hc])
    have h_step_52757 : (0 : ℤ) < (logDef_82 η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (logDef_82 η' : ℝ) := by exact_mod_cast hW
    have h_step_54076 : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 aux_sym_7472.1)
    have aux_sym_2439 : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) := Int.ediv_nonneg (by omega) h_step_52757.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logDef_82 η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_step_52757.ne'
    have hqW : (logDef_82 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (logDef_82 η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have h_step_48525 : (logDef_82 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 aux_sym_7472.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have h_step_50213 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * logDef_82 η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ)).toNat ∈ Finset.range (auxDef_2439 η' L) := by
      rw [Finset.mem_range]
      unfold auxDef_2439
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * logDef_82 η')⌉₊ := by
        have aux_sym_10106 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg aux_sym_2439
        rw [aux_sym_10106]
        exact h_step_50213.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ)).toNat ≤ ⌈L / (η' * logDef_82 η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold aux_sym_4541
      rw [if_pos ⟨h_step_54076, (Int.toNat_of_nonneg aux_sym_2439).symm⟩]
    · intro i _ hi
      unfold aux_sym_4541
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem aux_lem_2654 (hη : 0 < η') (i : ℕ) (τ : G) : auxDef_6286 η' (aux_sym_4541 η' L n F i τ) := by
  intro u
  simp only [aux_sym_4541, aux_sym_287, aux_eq_lem_287 hη]

theorem aux_eq_zero_lem_736 (hη : 0 < η') (h_step_21851 : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * logDef_82 η') * η' ∨ (⌈L / η'⌉ + (i + 1) * logDef_82 η') * η' ≤ u) :
    aux_sym_4541 η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := log_le_lem_461 hη h_step_21851
  unfold aux_sym_4541
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have h_step_52757 : (0 : ℤ) < (logDef_82 η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logDef_82 η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_step_52757.ne'
  have aux_sym_7858 := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) h_step_52757
  rw [h2] at e1
  have hm : (logDef_82 η' : ℤ) * (i : ℤ) = (i : ℤ) * (logDef_82 η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (logDef_82 η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (logDef_82 η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (logDef_82 η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (logDef_82 η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := aux_le_lem_1587 hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem aux_sym_6456 {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    aux_sym_4541 η' L n F i τ u = 0 ∨ aux_sym_4541 η' L n F i' τ u = 0 := by
  unfold aux_sym_4541
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_82 η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end complexDef_540

end aux_sym_10207
