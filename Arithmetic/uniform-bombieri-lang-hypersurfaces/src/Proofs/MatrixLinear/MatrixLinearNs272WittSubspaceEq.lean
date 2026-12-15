import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

variable {m : ℕ}

theorem witt_subspace_eq_of_sum_lem_14 (w : Fin m → ℕ) (μ : Fin m →₀ ℕ) : Finsupp.weight w μ = ∑ j, μ j * w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

def CoreArithmeticNs2044 (w : Fin m → ℕ) (n : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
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

theorem coeff_iff_lem_78 {w : Fin m → ℕ} {n : ℕ} {f : MvPowerSeries (Fin m) ℂ} :
    f ∈ CoreArithmeticNs2044 w n ↔ ∀ μ, Finsupp.weight w μ < n → coeff μ f = 0 := Iff.rfl

theorem ideal_coeff_le_lem_2 (w : Fin m → ℕ) (a b : ℕ) : CoreArithmeticNs2044 w a * CoreArithmeticNs2044 w b ≤ CoreArithmeticNs2044 w (a + b) := by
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

theorem matrix_linear_eq_zero_lem_1136 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) : idealDef_180 m ≤ CoreArithmeticNs2044 w 1 := by
  intro f hf μ hμ
  have h0 : μ = 0 := by
    ext j
    by_contra hj
    rw [witt_subspace_eq_of_sum_lem_14] at hμ
    have h1 : μ j * w j ≤ ∑ i, μ i * w i :=
      Finset.single_le_sum (f := fun i => μ i * w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : 1 ≤ μ j * w j := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hj) (hw j)
    simp at hj
    omega
  rw [h0, coeff_zero_eq_constantCoeff_apply]
  exact hf

theorem ideal_abs_le_lem_8 (w : Fin m → ℕ) (hw : ∀ j, 1 ≤ w j) (n : ℕ) : idealDef_180 m ^ n ≤ CoreArithmeticNs2044 w n := by
  induction n with
  | zero =>
    intro f _ μ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (matrix_linear_eq_zero_lem_1136 w hw)).trans (ideal_coeff_le_lem_2 w n 1)

open Classical in
def poly_tot_deg_mem_of_mvpoly_lem (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) : MvPowerSeries (Fin m) ℂ :=
  fun ν => if (∀ i : Fin m, i < j → ν i = 0) then coeff (ν + Finsupp.single j 1) f else 0

theorem coeff_eq_zero_lem_320 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) (μ : Fin m →₀ ℕ) :
    coeff μ (X j * poly_tot_deg_mem_of_mvpoly_lem f j) =
      if 1 ≤ μ j ∧ ∀ i : Fin m, i < j → μ i = 0 then coeff μ f else 0 := by
  classical
  rw [show (X j : MvPowerSeries (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 from rfl,
    coeff_monomial_mul]
  by_cases h1 : 1 ≤ μ j
  · rw [if_pos (Finsupp.single_le_iff.mpr h1), one_mul]
    have hsub : ∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = μ i := by
      intro i hi
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hi).symm, Nat.sub_zero]
    have matrix_linear_le_lem_250 : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    show (if (∀ i : Fin m, i < j → (μ - Finsupp.single j 1 : Fin m →₀ ℕ) i = 0) then
        coeff (μ - Finsupp.single j 1 + Finsupp.single j 1) f else 0) = _
    rw [matrix_linear_le_lem_250]
    by_cases h2 : ∀ i : Fin m, i < j → μ i = 0
    · rw [if_pos (fun i hi => (hsub i hi).trans (h2 i hi)), if_pos ⟨h1, h2⟩]
    · rw [if_neg (fun h => h2 fun i hi => (hsub i hi).symm.trans (h i hi)), if_neg (fun h => h2 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.mp h)), if_neg (fun h => h1 h.1)]

theorem sum_eq_lem_1494 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0) :
    f = ∑ j, X j * poly_tot_deg_mem_of_mvpoly_lem f j := by
  classical
  ext μ
  rw [map_sum]
  simp_rw [coeff_eq_zero_lem_320]
  by_cases hμ : μ = 0
  · subst hμ
    rw [coeff_zero_eq_constantCoeff_apply, h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  · have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun j : Fin m => μ j ≠ 0).Nonempty := by
      by_contra h
      apply hμ
      ext j
      by_contra hj
      exact h ⟨j, by simpa using hj⟩
    set ideal_zmod_eventually_lem := (Finset.univ.filter fun j : Fin m => μ j ≠ 0).min' coeff_ne_zero_of_val_lem with hj0
    have h_ne_zero_hyp_600 : μ ideal_zmod_eventually_lem ≠ 0 := by
      have := Finset.min'_mem _ coeff_ne_zero_of_val_lem
      rw [← hj0] at this
      simpa using this
    have artin_galois_exists_of_submodule_matrix_lem : ∀ i : Fin m, μ i ≠ 0 → ideal_zmod_eventually_lem ≤ i := fun i hi =>
      Finset.min'_le _ i (by simpa using hi)
    rw [Finset.sum_eq_single ideal_zmod_eventually_lem]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr h_ne_zero_hyp_600, fun i hi => by
        by_contra h; exact absurd (artin_galois_exists_of_submodule_matrix_lem i h) (not_le.mpr hi)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (artin_galois_exists_of_submodule_matrix_lem j (by omega)) (not_le.mpr h)
      · exact h_ne_zero_hyp_600 (h2 ideal_zmod_eventually_lem h)
    · intro h
      exact absurd (Finset.mem_univ ideal_zmod_eventually_lem) h

theorem matrix_linear_mem_of_coeff_lem_6 (f : MvPowerSeries (Fin m) ℂ) (h0 : constantCoeff f = 0)
    (h1 : ∀ k, coeff (Finsupp.single k 1) f = 0) : f ∈ idealDef_180 m ^ 2 := by
  rw [sum_eq_lem_1494 f h0, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
  · show X j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, constantCoeff_X]
  · show poly_tot_deg_mem_of_mvpoly_lem f j ∈ RingHom.ker constantCoeff
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply]
    show (if (∀ i : Fin m, i < j → (0 : Fin m →₀ ℕ) i = 0) then
        coeff (0 + Finsupp.single j 1) f else 0) = 0
    rw [zero_add]
    simp [h1]

theorem matrix_linear_prop_of_submodule_mono_lem {P : Type} [CommRing P] [Algebra ℂ P] (Φ : P →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ (c : ℂ) (q : P), Φ (c • q) = c • Φ q) (E : ℕ → Submodule ℂ P)
    (val_fld_2826 : (1 : P) ∈ E 0) (h_mono_hyp_18 : Monotone E)
    (h_step_hyp_37448 : ∀ (a b : ℕ) (x y : P), x ∈ E a → y ∈ E b → x * y ∈ E (a + b))
    {ι : Type} (s : Finset ι) (ℓ : ι → P) (h_mem_hyp_102 : ∀ i ∈ s, ℓ i ∈ E 2)
    (h_mem_hyp_1648 : ∀ i ∈ s, Φ (ℓ i) ∈ idealDef_180 m)
    (h_mem_hyp_2074 : ∀ r ∈ idealDef_180 m, ∃ c : ι → ℂ, r - ∑ i ∈ s, c i • Φ (ℓ i) ∈ idealDef_180 m ^ 2) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ E (2 * n), f - Φ q ∈ idealDef_180 m ^ n := by
  have hD : ∀ (k : ℕ) (g : MvPowerSeries (Fin m) ℂ), g ∈ idealDef_180 m ^ k →
      ∃ q ∈ E (2 * k), Φ q ∈ idealDef_180 m ^ k ∧ g - Φ q ∈ idealDef_180 m ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro g _
      refine ⟨constantCoeff g • (1 : P), Submodule.smul_mem _ _ val_fld_2826, by simp, ?_⟩
      rw [hΦ, map_one, zero_add, pow_one]
      show _ ∈ RingHom.ker constantCoeff
      rw [RingHom.mem_ker, map_sub, smul_eq_C_mul, mul_one, constantCoeff_C, sub_self]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro g1 hg1 r hr
        obtain ⟨witt_subspace_eq_lem_336, h_step_hyp_4046, h_step_hyp_18728, polynomial_rings_eq_lem_774⟩ := ih g1 hg1
        obtain ⟨c, hc⟩ := h_mem_hyp_2074 r hr
        set l' : P := ∑ i ∈ s, c i • ℓ i with hl'
        have h_mem_hyp_2590 : l' ∈ E 2 := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (h_mem_hyp_102 i hi)
        have h_step_hyp_20106 : Φ l' = ∑ i ∈ s, c i • Φ (ℓ i) := by
          rw [hl', map_sum]
          exact Finset.sum_congr rfl fun i _ => hΦ _ _
        have h_mem_hyp_2150 : Φ l' ∈ idealDef_180 m := by
          rw [h_step_hyp_20106]
          exact Ideal.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (h_mem_hyp_1648 i hi)
        refine ⟨witt_subspace_eq_lem_336 * l', ?_, ?_, ?_⟩
        · have := h_step_hyp_37448 _ _ _ _ h_step_hyp_4046 h_mem_hyp_2590
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at this
        · rw [map_mul, pow_succ]
          exact Ideal.mul_mem_mul h_step_hyp_18728 h_mem_hyp_2150
        · rw [map_mul, show g1 * r - Φ witt_subspace_eq_lem_336 * Φ l' = (g1 - Φ witt_subspace_eq_lem_336) * r + Φ witt_subspace_eq_lem_336 * (r - Φ l') by ring]
          refine Ideal.add_mem _ ?_ ?_
          · rw [pow_succ]
            exact Ideal.mul_mem_mul polynomial_rings_eq_lem_774 hr
          · rw [show k + 1 + 1 = k + 2 by ring, pow_add]
            exact Ideal.mul_mem_mul h_step_hyp_18728 (by rw [h_step_hyp_20106]; exact hc)
      · rintro x y ⟨qx, h_step_hyp_330, h_step_hyp_42478, h_ideal_hyp_46⟩ ⟨h_step_hyp_7324, h_step_hyp_59252, h_step_hyp_13504, h_step_hyp_36240⟩
        refine ⟨qx + h_step_hyp_7324, Submodule.add_mem _ h_step_hyp_330 h_step_hyp_59252, by rw [map_add]; exact Ideal.add_mem _ h_step_hyp_42478 h_step_hyp_13504, ?_⟩
        rw [map_add, show x + y - (Φ qx + Φ h_step_hyp_7324) = (x - Φ qx) + (y - Φ h_step_hyp_7324) by ring]
        exact Ideal.add_mem _ h_ideal_hyp_46 h_step_hyp_36240
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ n ih =>
    intro f
    obtain ⟨q, h_ne_zero_hyp_1862, hq⟩ := ih f
    obtain ⟨q', h_step_hyp_36168, _, hq'⟩ := hD n _ hq
    refine ⟨q + q', h_mono_hyp_18 (by omega) (Submodule.add_mem _ h_ne_zero_hyp_1862 h_step_hyp_36168), ?_⟩
    rw [map_add, show f - (Φ q + Φ q') = f - Φ q - Φ q' by ring]
    exact hq'

theorem abs_le_lem_2002 (b : ℕ) : ∀ k : ℕ, (b + 1) ^ k ≤ b ^ k + k * (b + 1) ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := abs_le_lem_2002 b k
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

theorem matrix_linear_le_lem_1952 (X A C m : ℕ) (hC : 1 ≤ C) (h : ∀ k, 1 ≤ k → X * k ^ m ≤ (A * k + C) ^ m) :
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
  have e2 := abs_le_lem_2002 (A * n) (m + 1)
  simp only [Nat.add_sub_cancel] at e2
  have matrix_linear_eq_lem_9940 : (A * n + 1) ^ m ≤ ((A + 1) * n) ^ m := Nat.pow_le_pow_left (by nlinarith) m
  have matrix_linear_eq_lem_662 : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ X * n ^ (m + 1) := Nat.mul_le_mul_right _ hX
  have matrix_linear_eq_lem_8308 : n ^ (m + 1) ≤ (m + 1) * (A + 1) ^ m * n ^ m := by
    have : (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by
      calc (A ^ (m + 1) + 1) * n ^ (m + 1) ≤ (A * n + 1) ^ (m + 1) := matrix_linear_eq_lem_662.trans e1
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * (A * n + 1) ^ m := e2
        _ ≤ (A * n) ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := Nat.add_le_add_left (Nat.mul_le_mul_left _ matrix_linear_eq_lem_9940) _
        _ = A ^ (m + 1) * n ^ (m + 1) + (m + 1) * ((A + 1) * n) ^ m := by rw [mul_pow]
    rw [mul_pow] at this
    nlinarith
  have core_arithmetic_eq_lem_18972 : n ≤ (m + 1) * (A + 1) ^ m := by
    rw [pow_succ, mul_comm (n ^ m) n] at matrix_linear_eq_lem_8308
    exact Nat.le_of_mul_le_mul_right matrix_linear_eq_lem_8308 (Nat.pow_pos hn1)
  omega

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272
