module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureDistLogLe9
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureDistNnreal19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureFilterNs21

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem aux_le_lem_9213 (L : ℝ) : ∃ ω : AuxNs26, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have h_step_6784 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have aux_sym_5417 : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨AuxNs26.mk {P} (fun Q => if Q = P then 1 else 0) Λ h_step_24673 ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact h_step_6784
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ h_step_24673, one_mul]
    exact aux_sym_5417

private theorem dist_log_le_lem_15 (ω : AuxNs26) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (h_step_42370 : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (h_step_3066 : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have aux_sym_5417 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_15305 : 0 ≤ R₀ + 1 / S := by linarith
  have h_step_8519 : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.aux_sym_256 w.aux_sym_8186, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have h_step_20644 : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have h_step_36402 : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_15305
    have h_step_12701 : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_8519
    obtain ⟨z', hz', hd', -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS le_rfl hδ1 hRS (h_step_36402.trans h_step_42370) hBS
      (h_step_12701.trans h_step_3066) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ aux_sym_5417; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (dist_lem_19 _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem dist_list_le_lem {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          dist_lem_19 _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem eq_of_finset_lem_111 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    aux_sym_4518 s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem of_nnreal_card_lem_3 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    AuxNs207.AuxNs243 (aux_sym_10207.aux_sym_86.zmodNnrealDef_29 ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨h_step_962, -, h_step_14050⟩ := aux_sym_9897
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_step_15761
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_50861
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_6142 : 0 ≤ k := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35489 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_49552 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_45680 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_step_962 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_step_962
  have aux_sym_6640 : 1 ≤ k := le_trans (by norm_num) h_step_45680
  have h_step_33949 : k ≤ sc.T := by rw [h_step_35489]; exact le_self_pow₀ aux_sym_6640 (by norm_num)
  have h_step_41943 : sc.T ≤ G := sc.aux_sym_10381
  have h_step_515 : k ≤ G := h_step_33949.trans h_step_41943
  have aux_sym_4939 : 1 ≤ G := aux_sym_6640.trans h_step_515
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := fun α => aux_sym_9833.of_zmod_lem_169 (X := fun α o => X o α) hX α
  choose y hy h_step_33282 using fun α => (J α).approx _ (h_step_6166 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have h_step_54076 : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.aux_sym_7795 (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (h_step_54076 α) h_step_41509.le)
      (mul_le_mul_of_nonneg_right (h_step_54076 α) h_step_41509.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [aux_sym_4249.aux_sym_10020.aux_sym_9889]
    exact mul_le_mul (h_step_54076 α) (h_step_33282 α) dist_nonneg aux_sym_6142
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have h_step_23066 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) h_step_45680 10
    rw [← pow_mul] at this; exact this
  have aux_sym_7803 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ aux_sym_4939 : (1 : ℝ) ≤ G ^ 2) (pow_nonneg aux_sym_6142 10)
    rw [hS]; linarith
  have h_step_4953 : 100 ≤ S := le_trans (by norm_num) (h_step_23066.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have aux_sym_6035 : 0 ≤ 1 / S := by positivity
  have he0 := sc.aux_sym_1729
  have h_step_26057 : sc.e * sc.T ≤ 1 := (le_div_iff₀ aux_sym_4786).1 sc.aux_sym_2272
  have aux_sym_969 : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_31637 : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) h_step_45680 8
    rw [← pow_mul] at this; exact this
  have h_step_10197 : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right h_step_31637 (pow_nonneg aux_sym_6142 2)
    rw [e1]; linarith [pow_nonneg aux_sym_6142 2]
  have h_step_5530 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have h_step_18467 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) h_step_45680 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h_step_18467 (pow_nonneg aux_sym_6142 3)
    rw [e1]; linarith [pow_nonneg aux_sym_6142 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_step_16158 : k ^ 5 ≤ sc.T := by rw [h_step_35489]; exact pow_le_pow_right₀ aux_sym_6640 (by norm_num)
    have aux_sym_8524 : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_step_16158 he0.le
      rw [mul_comm sc.T] at this; linarith
    have h_step_23409 : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left aux_sym_8524 h_step_41509.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) h_step_23409 20
      _ ≤ sc.ω.Λ := sc.fld_1990
  have h_step_36012 : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ aux_sym_6640 (by norm_num)) aux_sym_7803 h_step_41509.le (pow_nonneg aux_sym_6142 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le aux_sym_6640 aux_sym_4939
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) aux_sym_6142
      _ = 2 * k ^ 2 * G := by ring
  have h_step_20973 : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right h_step_10197 h_step_41509.le)
  have h_step_42370 : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    h_step_20973.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left aux_sym_7803 (pow_nonneg aux_sym_6142 10))
  have h_step_39578 : Real.log S ≤ 12 * G := by
    have h_step_50900 : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ aux_sym_6142 h_step_515 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 h_step_50900
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_11017 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_6640 two_ne_zero) h_step_41509.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_6640) aux_sym_4939
    linarith
  have h_step_53716 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) h_step_39578 h_step_46413 (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ aux_sym_6640 two_ne_zero) aux_sym_7803 h_step_41509.le (pow_nonneg aux_sym_6142 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have h_step_3066 : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm h_step_53716 (by positivity) aux_sym_6142
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right h_step_5530 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, h_step_43703⟩ := dist_log_le_lem_15 sc.ω h_step_4953 hΛ h_step_36012 h_step_36012 hRS hRS h_step_42370 h_step_3066 (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have h_step_37899 := dist_list_le_lem (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz h_step_43703 h_step_37899
  have hY : (aux_sym_10207.aux_sym_86.zmodNnrealDef_29 ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [h_step_49552]; exact h_step_20973
  · rw [h_step_49552]; exact h_step_3066
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add h_step_43703 h_step_37899).trans ?_)
    have h_step_48677 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := h_step_14050
      rw [Real.rpow_neg aux_sym_4786.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have h_step_44386 : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h h_step_44386.le
        _ = 1 := inv_mul_cancel₀ h_step_44386.ne'
    have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have h_step_51508 : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
      have h_step_38920 : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm h_step_51508 (by positivity) aux_sym_6142
      have h_step_16911 : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_6640 (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (h_step_38920.trans h_step_16911) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have h_step_36102 : k ^ 2 ≤ sc.T := by rw [h_step_35489]; exact pow_le_pow_right₀ aux_sym_6640 (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right h_step_36102 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end aux_sym_10207.MeasureFilterNs21

