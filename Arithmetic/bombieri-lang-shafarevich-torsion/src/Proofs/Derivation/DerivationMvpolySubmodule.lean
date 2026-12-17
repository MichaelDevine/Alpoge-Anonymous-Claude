module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs2225

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def auxDef_8631 (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (auxDef_8631 E δ₀ j F) - (2 * j : A) * E δ₀ * auxDef_8631 E δ₀ j F

def derivationFinsetSumDef_7 (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * auxDef_8631 E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem aux_eq_lem_10002 (j : ℕ) (F G : A) :
    auxDef_8631 E δ₀ j (F + G) = auxDef_8631 E δ₀ j F + auxDef_8631 E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [auxDef_8631, ih, map_add]
    ring

theorem aux_eq_lem_15304 {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    auxDef_8631 E δ₀ j (s * F) = s * auxDef_8631 E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [auxDef_8631, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem aux_eq_lem_16081 (F G : A) :
    derivationFinsetSumDef_7 p E δ₀ ρ (F + G) = derivationFinsetSumDef_7 p E δ₀ ρ F + derivationFinsetSumDef_7 p E δ₀ ρ G := by
  simp only [derivationFinsetSumDef_7, aux_eq_lem_10002, mul_add, smul_add, Finset.sum_add_distrib]

theorem aux_eq_zero_lem_1478 (j : ℕ) : auxDef_8631 E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [auxDef_8631, ih, map_zero, mul_zero, sub_zero]

theorem sum_eq_of_finset_lem_164 {β : Type} (s : Finset β) (f : β → A) :
    derivationFinsetSumDef_7 p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, derivationFinsetSumDef_7 p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [derivationFinsetSumDef_7, aux_eq_zero_lem_1478]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, aux_eq_lem_16081, ih]

theorem aux_eq_lem_15276 {s : A} (hs : E s = 0) (F : A) :
    derivationFinsetSumDef_7 p E δ₀ ρ (s * F) = s * derivationFinsetSumDef_7 p E δ₀ ρ F := by
  simp only [derivationFinsetSumDef_7, Finset.mul_sum, aux_eq_lem_15304 E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem eq_of_alg_hom_lem_34 (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (derivationFinsetSumDef_7 p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [derivationFinsetSumDef_7, map_sum, Finset.sum_eq_single 0]
  · simp [auxDef_8631]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem aux_lem_28328 (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    auxDef_8631 E δ₀ (j + 1) (ρ * F) =
      ρ * auxDef_8631 E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * auxDef_8631 E δ₀ j F := by
  induction j with
  | zero =>
    simp only [auxDef_8631, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : auxDef_8631 E δ₀ (j + 1) F =
        δ₀ * E (auxDef_8631 E δ₀ j F) - (2 * j : A) * E δ₀ * auxDef_8631 E δ₀ j F := rfl
    have hL : auxDef_8631 E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (auxDef_8631 E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * auxDef_8631 E δ₀ (j + 1) (ρ * F) := rfl
    have hR : auxDef_8631 E δ₀ (j + 1 + 1) F = δ₀ * E (auxDef_8631 E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * auxDef_8631 E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem of_prime_lem_111 [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    derivationFinsetSumDef_7 p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * auxDef_8631 E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * auxDef_8631 E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        auxDef_8631 E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, auxDef_8631, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), aux_lem_28328 E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have aux_sym_5406 : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * auxDef_8631 E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            auxDef_8631 E δ₀ m F) := by
        rw [← hfac, mul_smul, ← aux_sym_5406]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * auxDef_8631 E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            auxDef_8631 E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [derivationFinsetSumDef_7, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (aux_sym_6440 : ℝ → Submodule K A)

theorem aux_mem_lem_1866
    (hmul : ∀ a b x y, x ∈ aux_sym_6440 a → y ∈ aux_sym_6440 b → x * y ∈ aux_sym_6440 (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ aux_sym_6440 b) (hx : x ∈ aux_sym_6440 a) (n : ℕ) : y ^ n * x ∈ aux_sym_6440 (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem aux_mem_lem_144
    (hmul : ∀ a b x y, x ∈ aux_sym_6440 a → y ∈ aux_sym_6440 b → x * y ∈ aux_sym_6440 (a + b))
    (hmono : ∀ a b, a ≤ b → aux_sym_6440 a ≤ aux_sym_6440 b) {c e d : ℝ}
    (hδ : δ₀ ∈ aux_sym_6440 c) (hE : ∀ a x, x ∈ aux_sym_6440 a → E x ∈ aux_sym_6440 (a + e)) {F : A} (hF : F ∈ aux_sym_6440 d)
    (j : ℕ) : auxDef_8631 E δ₀ j F ∈ aux_sym_6440 (d + j * (c + e)) := by
  induction j with
  | zero => simp only [auxDef_8631, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [auxDef_8631]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * auxDef_8631 E δ₀ j F) ∈
          aux_sym_6440 (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * auxDef_8631 E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * auxDef_8631 E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem aux_mem_lem_2520
    (hmul : ∀ a b x y, x ∈ aux_sym_6440 a → y ∈ aux_sym_6440 b → x * y ∈ aux_sym_6440 (a + b))
    (hmono : ∀ a b, a ≤ b → aux_sym_6440 a ≤ aux_sym_6440 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ aux_sym_6440 c) (hρ : ρ ∈ aux_sym_6440 r) (hE : ∀ a x, x ∈ aux_sym_6440 a → E x ∈ aux_sym_6440 (a + e)) {F : A}
    (hF : F ∈ aux_sym_6440 d) : derivationFinsetSumDef_7 p E δ₀ ρ F ∈ aux_sym_6440 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold derivationFinsetSumDef_7
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have h_step_3961 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := aux_mem_lem_144 (E := E) (δ₀ := δ₀) (aux_sym_6440 := aux_sym_6440) hmul hmono hδ hE hF j
  have h1 := aux_mem_lem_1866 aux_sym_6440 hmul hδ hG (2 * (p - 1 - j))
  have h_step_21045 : -ρ ∈ aux_sym_6440 r := Submodule.neg_mem _ hρ
  have h2 := aux_mem_lem_1866 aux_sym_6440 hmul h_step_21045 h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_step_3961
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub h_step_3961]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem aux_le_lem_784 (h_step_28124 : E ρ = δ₀) (h_step_44265 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ aux_sym_6440 a → y ∈ aux_sym_6440 b → x * y ∈ aux_sym_6440 (a + b))
    (hmono : ∀ a b, a ≤ b → aux_sym_6440 a ≤ aux_sym_6440 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ aux_sym_6440 c) (hρ : ρ ∈ aux_sym_6440 r) (hE : ∀ a x, x ∈ aux_sym_6440 a → E x ∈ aux_sym_6440 (a + e)) {F : A}
    (hF : F ∈ aux_sym_6440 d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ aux_sym_6440 (d + j * (r + 2 * c + e)) ∧
      auxDef_8631 E δ₀ j (ρ₁ * F) = ρ₁ * auxDef_8631 E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [auxDef_8631]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := auxDef_8631 E δ₀ j F with h_step_15761
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨h_step_31370, h_step_20093⟩ := hY (by omega)
    have hG := aux_mem_lem_144 (E := E) (δ₀ := δ₀) (aux_sym_6440 := aux_sym_6440) hmul hmono hδ hE hF j
    rw [← h_step_15761] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := aux_mem_lem_1866 aux_sym_6440 hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ h_step_31370)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ h_step_31370)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) h_step_31370)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have aux_sym_7858 : p - 1 = m + j := by omega
      rw [e1] at h_step_20093
      rw [e2]
      simp only [auxDef_8631]
      rw [h_step_20093, ← h_step_15761, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        h_step_44265, h_step_28124, aux_sym_7858, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem aux_eq_lem_4560 (h_step_28124 : E ρ = δ₀)
    (h_step_44265 : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ aux_sym_6440 a → y ∈ aux_sym_6440 b → x * y ∈ aux_sym_6440 (a + b))
    (hmono : ∀ a b, a ≤ b → aux_sym_6440 a ≤ aux_sym_6440 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ aux_sym_6440 c) (hρ : ρ ∈ aux_sym_6440 r) (hE : ∀ a x, x ∈ aux_sym_6440 a → E x ∈ aux_sym_6440 (a + e)) {F : A}
    (hF : F ∈ aux_sym_6440 d) : ∃ Y ∈ aux_sym_6440 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      derivationFinsetSumDef_7 p E δ₀ ρ (ρ₁ * F) = ρ₁ * derivationFinsetSumDef_7 p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => aux_le_lem_784 p E δ₀ ρ ρ₁ aux_sym_6440 h_step_28124 h_step_44265 hmul hmono hc he hr hδ hρ
    hE hF j
  choose aux_sym_7938 h_step_10042 using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * aux_sym_7938 j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have h_step_3961 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨h_step_31370, -⟩ := h_step_10042 j (by omega)
    have h1 := aux_mem_lem_1866 aux_sym_6440 hmul hδ h_step_31370 (2 * (p - 1 - j))
    have h_step_6362 : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * aux_sym_7938 j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * aux_sym_7938 j) := by
      rw [Algebra.smul_def]; simp
    rw [h_step_6362]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast h_step_3961
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub h_step_3961]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold derivationFinsetSumDef_7
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h_step_3961 : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, h_step_20093⟩ := h_step_10042 j h_step_3961
    rw [h_step_20093, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have aux_sym_5406 : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel h_step_3961]
    rw [aux_sym_5406, neg_pow]
    ring

end Taylor

end aux_sym_5167.aux_sym_6953.AuxNs2225
