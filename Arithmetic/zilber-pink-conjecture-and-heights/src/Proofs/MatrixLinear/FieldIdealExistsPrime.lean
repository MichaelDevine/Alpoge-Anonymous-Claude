module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem ideal_exists_of_prime_lem_4 [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with h_step_hyp_616
  rcases Nat.eq_zero_or_pos N with val_fld_4070 | h_le_hyp_1950
  · subst val_fld_4070
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := h_le_hyp_1950.ne'
  by_cases hp0 : p = 0
  · by_cases h_step_hyp_63464 : 𝔓 = ⊥
    · have core_arithmetic_eq_lem_15176 : val a = 0 := by
        by_contra h
        have h1 := (zmodDef_48 a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, h_step_hyp_63464] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have h_step_hyp_59882 : ε N = 1 := by
        have h1 := prop_fld_734 N
        rw [h_step_hyp_63464] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have h_mem_hyp_1836 : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have coeff_ne_zero_of_val_lem : 𝔪 ≠ 𝔓 := by
          rw [h_step_hyp_63464]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 h_mem_hyp_1836)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) coeff_ne_zero_of_val_lem
        rw [h_step_hyp_59882] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [core_arithmetic_eq_lem_15176]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [core_arithmetic_eq_lem_15176, ← hu]
      simp
    · have h_lt_hyp_1128 : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm h_step_hyp_63464)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [h_lt_hyp_1128]⟩, ⟨0, p ^ val a, by simp, by simp [h_lt_hyp_1128]⟩⟩
  have h_mem_hyp_3468 : p ∈ 𝔓 := by
    have h1 := (zmodDef_48 p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have h_ne_hyp_204 : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at h_mem_hyp_3468; exact (Submodule.mem_bot _).1 h_mem_hyp_3468)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h_ne_hyp_204
  have hcop : ∀ S : Ideal O, ¬ S ≤ 𝔓 → 𝔓 ⊔ S = ⊤ := fun S hS => by
    by_contra h
    exact hS (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  have hL : ∀ (S : Ideal O) (k : ℕ), 𝔓 ⊔ S = ⊤ → 𝔓 ^ k ≤ 𝔓 ^ k * S ⊔ 𝔓 ^ N := by
    intro S k hS
    rcases le_total N k with hk | hk
    · exact (Ideal.pow_le_pow_right hk).trans le_sup_right
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : S ⊔ 𝔓 ^ m = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).pow_left).symm
      calc 𝔓 ^ k = 𝔓 ^ k * (S ⊔ 𝔓 ^ m) := by rw [h1, Ideal.mul_top]
        _ = 𝔓 ^ k * S ⊔ 𝔓 ^ (k + m) := by rw [Ideal.mul_sup, pow_add]
        _ ≤ _ := le_rfl
  have hfac : ∀ y : O, y ≠ 0 → ∃ S : Ideal O, Ideal.span {y} = 𝔓 ^ val y * S ∧ 𝔓 ⊔ S = ⊤ := by
    intro y hy
    have hle : Ideal.span {y} ≤ 𝔓 ^ val y :=
      (Ideal.span_singleton_le_iff_mem _).2 ((zmodDef_48 y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (zmodDef_48 y hy _).1 h2
    omega
  have h_step_hyp_62906 : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, core_arithmetic_eq_lem_15176⟩
  obtain ⟨R, hR, h_le_hyp_12520⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have h_ideal_norm_ideal_lt_hyp_2 : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_le_hyp_8460 : ε N ∈ R ^ N := by
    have matrix_linear_eq_lem_10524 : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have h_le_hyp_8250 : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h_mem_hyp_1154 : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact h_le_hyp_8250 ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have coeff_ne_zero_of_val_lem : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← h_le_hyp_12520]
        exact sup_le h.ge h_le_hyp_8250
      have h_mem_hyp_3804 : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime h_mem_hyp_1154 coeff_ne_zero_of_val_lem)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 h_mem_hyp_3804))
    have h_le_hyp_13870 : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 matrix_linear_eq_lem_10524).pow_right)
    have matrix_linear_le_lem_796 : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [h_le_hyp_13870]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, complex_analytic_ne_zero_lem_68⟩ := Submodule.mem_sup.1 matrix_linear_le_lem_796
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have h_le_hyp_7788 : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [h_ideal_norm_ideal_lt_hyp_2] at h_le_hyp_7788
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) h_le_hyp_7788
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [complex_analytic_ne_zero_lem_68]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_le_hyp_12520).pow
    rw [h_ideal_norm_ideal_lt_hyp_2, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ h_le_hyp_8460⟩
  obtain ⟨MatrixLinearNs2200, h_sum_hyp_320, h_step_hyp_39946⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_le_hyp_3060 : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_le_hyp_12520).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ h_le_hyp_3060 ((zmodDef_48 a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := h_step_hyp_62906 _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [h_sum_hyp_320]
      exact hL _ _ h_step_hyp_39946 (Ideal.pow_mem_pow h_mem_hyp_3468 _)
    obtain ⟨c, x, h1, h2⟩ := h_step_hyp_62906 _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end AnalyticZeroFree.Field
