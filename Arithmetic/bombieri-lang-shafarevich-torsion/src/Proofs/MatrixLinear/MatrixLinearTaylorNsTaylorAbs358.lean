module
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceNs72

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearTaylorNs

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def absDef_358 (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (absDef_358 E δ₀ j F) - (2 * j : A) * E δ₀ * absDef_358 E δ₀ j F

def sumDef_406 (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * absDef_358 E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem matrix_linear_eq_lem_8502 (j : ℕ) (F G : A) :
    absDef_358 E δ₀ j (F + G) = absDef_358 E δ₀ j F + absDef_358 E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [absDef_358, ih, map_add]
    ring

theorem matrix_linear_eq_lem_12934 {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    absDef_358 E δ₀ j (s * F) = s * absDef_358 E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [absDef_358, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem matrix_linear_eq_lem_13586 (F G : A) :
    sumDef_406 p E δ₀ ρ (F + G) = sumDef_406 p E δ₀ ρ F + sumDef_406 p E δ₀ ρ G := by
  simp only [sumDef_406, matrix_linear_eq_lem_8502, mul_add, smul_add, Finset.sum_add_distrib]

theorem abs_sum_eq_zero_lem_10 (j : ℕ) : absDef_358 E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [absDef_358, ih, map_zero, mul_zero, sub_zero]

theorem sum_mem_lem_2136 {β : Type} (s : Finset β) (f : β → A) :
    sumDef_406 p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, sumDef_406 p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumDef_406, abs_sum_eq_zero_lem_10]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, matrix_linear_eq_lem_13586, ih]

theorem matrix_linear_eq_lem_12908 {s : A} (hs : E s = 0) (F : A) :
    sumDef_406 p E δ₀ ρ (s * F) = s * sumDef_406 p E δ₀ ρ F := by
  simp only [sumDef_406, Finset.mul_sum, matrix_linear_eq_lem_12934 E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem matrix_linear_eq_lem_2010 (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (sumDef_406 p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [sumDef_406, map_sum, Finset.sum_eq_single 0]
  · simp [absDef_358]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem matrix_linear_eq_lem_11954 (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    absDef_358 E δ₀ (j + 1) (ρ * F) =
      ρ * absDef_358 E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * absDef_358 E δ₀ j F := by
  induction j with
  | zero =>
    simp only [absDef_358, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : absDef_358 E δ₀ (j + 1) F =
        δ₀ * E (absDef_358 E δ₀ j F) - (2 * j : A) * E δ₀ * absDef_358 E δ₀ j F := rfl
    have hL : absDef_358 E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (absDef_358 E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * absDef_358 E δ₀ (j + 1) (ρ * F) := rfl
    have hR : absDef_358 E δ₀ (j + 1 + 1) F = δ₀ * E (absDef_358 E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * absDef_358 E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem matrix_linear_eq_of_prime_lem_44 [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    sumDef_406 p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * absDef_358 E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * absDef_358 E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        absDef_358 E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, absDef_358, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), matrix_linear_eq_lem_11954 E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have deriv_coeff_nat_deg_le_lem_6 : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * absDef_358 E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            absDef_358 E δ₀ m F) := by
        rw [← hfac, mul_smul, ← deriv_coeff_nat_deg_le_lem_6]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * absDef_358 E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            absDef_358 E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [sumDef_406, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (FilteredRingGrading : ℝ → Submodule K A)

theorem matrix_linear_mem_lem_1892
    (hmul : ∀ a b x y, x ∈ FilteredRingGrading a → y ∈ FilteredRingGrading b → x * y ∈ FilteredRingGrading (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ FilteredRingGrading b) (hx : x ∈ FilteredRingGrading a) (n : ℕ) : y ^ n * x ∈ FilteredRingGrading (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem witt_subspace_mem_of_supp_lem
    (hmul : ∀ a b x y, x ∈ FilteredRingGrading a → y ∈ FilteredRingGrading b → x * y ∈ FilteredRingGrading (a + b))
    (hmono : ∀ a b, a ≤ b → FilteredRingGrading a ≤ FilteredRingGrading b) {c e d : ℝ}
    (hδ : δ₀ ∈ FilteredRingGrading c) (hE : ∀ a x, x ∈ FilteredRingGrading a → E x ∈ FilteredRingGrading (a + e)) {F : A} (hF : F ∈ FilteredRingGrading d)
    (j : ℕ) : absDef_358 E δ₀ j F ∈ FilteredRingGrading (d + j * (c + e)) := by
  induction j with
  | zero => simp only [absDef_358, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [absDef_358]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * absDef_358 E δ₀ j F) ∈
          FilteredRingGrading (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * absDef_358 E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * absDef_358 E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem matrix_linear_mem_lem_2562
    (hmul : ∀ a b x y, x ∈ FilteredRingGrading a → y ∈ FilteredRingGrading b → x * y ∈ FilteredRingGrading (a + b))
    (hmono : ∀ a b, a ≤ b → FilteredRingGrading a ≤ FilteredRingGrading b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ FilteredRingGrading c) (hρ : ρ ∈ FilteredRingGrading r) (hE : ∀ a x, x ∈ FilteredRingGrading a → E x ∈ FilteredRingGrading (a + e)) {F : A}
    (hF : F ∈ FilteredRingGrading d) : sumDef_406 p E δ₀ ρ F ∈ FilteredRingGrading (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold sumDef_406
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have h_le_hyp_1098 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := witt_subspace_mem_of_supp_lem (E := E) (δ₀ := δ₀) (FilteredRingGrading := FilteredRingGrading) hmul hmono hδ hE hF j
  have h1 := matrix_linear_mem_lem_1892 FilteredRingGrading hmul hδ hG (2 * (p - 1 - j))
  have h_mem_hyp_1690 : -ρ ∈ FilteredRingGrading r := Submodule.neg_mem _ hρ
  have h2 := matrix_linear_mem_lem_1892 FilteredRingGrading hmul h_mem_hyp_1690 h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_1098
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_hyp_1098]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem matrix_linear_exists_lem_128 (h_step_hyp_31890 : E ρ = δ₀) (h_le_hyp_12318 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ FilteredRingGrading a → y ∈ FilteredRingGrading b → x * y ∈ FilteredRingGrading (a + b))
    (hmono : ∀ a b, a ≤ b → FilteredRingGrading a ≤ FilteredRingGrading b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ FilteredRingGrading c) (hρ : ρ ∈ FilteredRingGrading r) (hE : ∀ a x, x ∈ FilteredRingGrading a → E x ∈ FilteredRingGrading (a + e)) {F : A}
    (hF : F ∈ FilteredRingGrading d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ FilteredRingGrading (d + j * (r + 2 * c + e)) ∧
      absDef_358 E δ₀ j (ρ₁ * F) = ρ₁ * absDef_358 E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [absDef_358]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := absDef_358 E δ₀ j F with h_step_hyp_17858
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨h_log_le_hyp_598, h_diff_on_diff_hyp_14⟩ := hY (by omega)
    have hG := witt_subspace_mem_of_supp_lem (E := E) (δ₀ := δ₀) (FilteredRingGrading := FilteredRingGrading) hmul hmono hδ hE hF j
    rw [← h_step_hyp_17858] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := matrix_linear_mem_lem_1892 FilteredRingGrading hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ h_log_le_hyp_598)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ h_log_le_hyp_598)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) h_log_le_hyp_598)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have matrix_linear_eq_lem_9940 : p - 1 = m + j := by omega
      rw [e1] at h_diff_on_diff_hyp_14
      rw [e2]
      simp only [absDef_358]
      rw [h_diff_on_diff_hyp_14, ← h_step_hyp_17858, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        h_le_hyp_12318, h_step_hyp_31890, matrix_linear_eq_lem_9940, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem matrix_linear_exists_lem_404 (h_step_hyp_31890 : E ρ = δ₀)
    (h_le_hyp_12318 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ FilteredRingGrading a → y ∈ FilteredRingGrading b → x * y ∈ FilteredRingGrading (a + b))
    (hmono : ∀ a b, a ≤ b → FilteredRingGrading a ≤ FilteredRingGrading b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ FilteredRingGrading c) (hρ : ρ ∈ FilteredRingGrading r) (hE : ∀ a x, x ∈ FilteredRingGrading a → E x ∈ FilteredRingGrading (a + e)) {F : A}
    (hF : F ∈ FilteredRingGrading d) : ∃ Y ∈ FilteredRingGrading (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      sumDef_406 p E δ₀ ρ (ρ₁ * F) = ρ₁ * sumDef_406 p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => matrix_linear_exists_lem_128 p E δ₀ ρ ρ₁ FilteredRingGrading h_step_hyp_31890 h_le_hyp_12318 hmul hmono hc he hr hδ hρ
    hE hF j
  choose IsCoreArithmeticEqPred2136 h_finite_hyp_36 using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * IsCoreArithmeticEqPred2136 j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h_le_hyp_1098 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨h_log_le_hyp_598, -⟩ := h_finite_hyp_36 j (by omega)
    have h1 := matrix_linear_mem_lem_1892 FilteredRingGrading hmul hδ h_log_le_hyp_598 (2 * (p - 1 - j))
    have h_eq_hyp_1098 : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * IsCoreArithmeticEqPred2136 j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * IsCoreArithmeticEqPred2136 j) := by
      rw [Algebra.smul_def]; simp
    rw [h_eq_hyp_1098]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_1098
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub h_le_hyp_1098]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold sumDef_406
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h_le_hyp_1098 : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, h_diff_on_diff_hyp_14⟩ := h_finite_hyp_36 j h_le_hyp_1098
    rw [h_diff_on_diff_hyp_14, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have deriv_coeff_nat_deg_le_lem_6 : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel h_le_hyp_1098]
    rw [deriv_coeff_nat_deg_le_lem_6, neg_pow]
    ring

end Taylor

end Arithmetic2.AbelianHeights.MatrixLinearTaylorNs
