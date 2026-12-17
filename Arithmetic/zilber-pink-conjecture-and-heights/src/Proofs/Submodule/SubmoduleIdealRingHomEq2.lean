import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392.Z

noncomputable section

variable {m : ℕ}

theorem aux_lem_11979 (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def AuxNs3503 (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    rw [map_add, ha μ hμ, hb μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    intro s f hf μ hμ
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hp'
    rw [hf p.2 (by omega), mul_zero]

theorem coeff_finsupp_iff_of_complex_lem {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ AuxNs3503 w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem aux_le_lem_2762 (w : Fin m → ℕ) (a b : ℕ) : AuxNs3503 w a * AuxNs3503 w b ≤ AuxNs3503 w (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg μ hμ
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := congrArg (Finsupp.weight w) (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
  rw [map_add] at hp'
  by_cases h1 : Finsupp.weight w p.1 < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem aux_le_lem_6990 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : aux_sym_6263 m ≤ AuxNs3503 w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [aux_lem_11979] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem aux_le_lem_10127 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : aux_sym_6263 m ^ n ≤ AuxNs3503 w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (aux_le_lem_6990 w hw)).trans (aux_le_lem_2762 w n 1)

open Classical in
def aux_decl_365 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem coeff_eq_zero_of_complex_lem_5 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * aux_decl_365 f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have aux_sym_1264 : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [aux_sym_1264]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem aux_decl_758 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * aux_decl_365 f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [coeff_eq_zero_of_complex_lem_5]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have aux_sym_8036 : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set aux_sym_3336 := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' aux_sym_8036 with hj0
    have h_step_16992 : μ aux_sym_3336 ≠ 0 := by
      have := Finset.min'_mem _ aux_sym_8036
      rw [← hj0] at this
      simpa using this
    have aux_sym_2099 : ∀ i : Fin m, μ i ≠ 0 → aux_sym_3336 ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single aux_sym_3336]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr h_step_16992, fun i hi => by
        by_contra h; exact absurd (aux_sym_2099 i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (aux_sym_2099 j (by omega)) (not_le.mpr h)
      · exact h_step_16992 (h2 aux_sym_3336 h)
    · intro h
      exact absurd (Finset.mem_univ aux_sym_3336) h

theorem mem_of_complex_coeff_lem (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ aux_sym_6263 m ^ 2 := by
  rw [aux_decl_758 f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show aux_decl_365 f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem complex_mem_of_submodule_ring_hom_lem {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (aux_sym_4735 : (1 : P) ∈ E 0) (h_step_32075 : Monotone E)
    (h_step_33062 : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (h_step_1156 : ∀ i ∈ s, ℓ i ∈ E 2)
    (h_step_20545 : ∀ i ∈ s, Φ (ℓ i) ∈ aux_sym_6263 m)
    (h_step_26873 : ∀ r ∈ aux_sym_6263 m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ aux_sym_6263 m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ aux_sym_6263 m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ aux_sym_6263 m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ aux_sym_6263 m ^ k ∧ g - Φ q ∈ aux_sym_6263 m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ aux_sym_4735, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨aux_sym_1323, h_step_3564, h_step_16546, aux_sym_1386⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := h_step_26873 r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have h_step_33470 : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h_step_1156 i hi)
        have h_step_17791 : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have h_step_27950 : Φ l' ∈ aux_sym_6263 m := by
          rw [h_step_17791]
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (h_step_20545 i hi)
        refine ⟨aux_sym_1323 * l', ?_, ?_, ?_⟩
        · have := h_step_33062 _ _ _ _ h_step_3564 h_step_33470
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul h_step_16546 h_step_27950
        · rw [map_mul, show g1 * r - Φ aux_sym_1323 * Φ l' = (g1 - Φ aux_sym_1323) * r + Φ aux_sym_1323 * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul aux_sym_1386 hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul h_step_16546 (by rw [h_step_17791]; exact hc)
      · rintro x y ⟨qx, h_step_261, h_step_37494, h_step_14307⟩ ⟨h_step_6418, h_step_52428, h_step_11907, h_step_31961⟩
        refine ⟨qx + h_step_6418, Submodule.add_mem _ h_step_261 h_step_52428, by rw [map_add]; exact Ideal.add_mem _ h_step_37494 h_step_11907, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ h_step_6418) = (x - Φ qx) + (y - Φ h_step_6418) by ring]
        exact Ideal.add_mem _ h_step_14307 h_step_31961
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, h_step_49614, hq⟩ := ih f
    obtain ⟨q', h_step_31901, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', h_step_32075 (by omega) (Submodule.add_mem _ h_step_49614 h_step_31901), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem aux_le_lem_8592 (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := aux_le_lem_8592 b k
    have hb : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      calc (b + 1) ^ (k + 1 + 1) = (b + 1) ^ (k + 1) * (b + 1) := pow_succ _ _
        _ ≤ (b ^ (k + 1) + (k + 1) * (b + 1) ^ k) * (b + 1) := Nat.mul_le_mul_right _ ih
        _ = b ^ (k + 1 + 1) + b ^ (k + 1) + (k + 1) * (b + 1) ^ (k + 1) := by ring
        _ ≤ b ^ (k + 1 + 1) + (k + 1 + 1) * (b + 1) ^ (k + 1) := by
          have h2 : b ^ (k + 1) ≤ (b + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
          nlinarith [h2]

theorem aux_le_lem_8387 (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
    X ≤ A ^ m := by
  have h2 : ∀ n, 1 ≤ n → X * n ^ m ≤ (A * n + 1) ^ m := by
    intro n hn
    have := h (C * n) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
    rw [show A * (C * n) + C = C * (A * n + 1) by ring, mul_pow, mul_pow,
      show X * (C ^ m * n ^ m) = C ^ m * (X * n ^ m) by ring] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))
  rcases m with _ | m
  · simpa using h2 1 le_rfl
  by_contra hX
  push Not at hX
  set n := (m + 1) * (A + 1) ^ m + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have e1 := h2 n hn1
  have e2 := aux_le_lem_8592 (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have aux_sym_7858 : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have aux_sym_755 : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have aux_sym_6595 : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := aux_sym_755.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ aux_sym_7858) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have aux_sym_8197 : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at aux_sym_6595
    exact Nat.le_of_mul_le_mul_right aux_sym_6595 (Nat.pow_pos hn1)
  omega

end

end aux_sym_8266.aux_sym_6392.AuxNs831
