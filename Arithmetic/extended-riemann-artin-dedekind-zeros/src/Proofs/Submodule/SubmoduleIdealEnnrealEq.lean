module
public import Proofs.Matrix.MatrixIdealEnnreal2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem ideal_eq_lem_31 [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : idealDef_36 P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with h_step_493
  rcases Nat.eq_zero_or_pos N with aux_sym_6804 | h_step_7190
  · subst aux_sym_6804
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := h_step_7190.ne'
  by_cases hp0 : p = 0
  · by_cases h_step_56202 : 𝔓 = ⊥
    · have aux_sym_6589 : val a = 0 := by
        by_contra h
        have h1 := (aux_sym_1515 a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, h_step_56202] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have h_step_53003 : ε N = 1 := by
        have h1 := aux_sym_3785 N
        rw [h_step_56202] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have h_step_23205 : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have aux_sym_8036 : 𝔪 ≠ 𝔓 := by
          rw [h_step_56202]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 h_step_23205)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) aux_sym_8036
        rw [h_step_53003] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [aux_sym_6589]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [aux_sym_6589, ← hu]
      simp
    · have h_step_28058 : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm h_step_56202)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [h_step_28058]⟩, ⟨0, p ^ val a, by simp, by simp [h_step_28058]⟩⟩
  have h_step_44912 : p ∈ 𝔓 := by
    have h1 := (aux_sym_1515 p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have h_step_24285 : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at h_step_44912; exact (Submodule.mem_bot _).1 h_step_44912)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h_step_24285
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
      (Ideal.span_singleton_le_iff_mem _).2 ((aux_sym_1515 y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (aux_sym_1515 y hy _).1 h2
    omega
  have h_step_55691 : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, aux_sym_6589⟩
  obtain ⟨R, hR, h_step_44942⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have h_step_12550 : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_step_30304 : ε N ∈ R ^ N := by
    have aux_sym_8282 : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have h_step_29600 : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h_step_14390 : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact h_step_29600 ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have aux_sym_8036 : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← h_step_44942]
        exact sup_le h.ge h_step_29600
      have h_step_48816 : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime h_step_14390 aux_sym_8036)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 h_step_48816))
    have h_step_50177 : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 aux_sym_8282).pow_right)
    have aux_sym_3753 : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [h_step_50177]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, aux_sym_9599⟩ := Submodule.mem_sup.1 aux_sym_3753
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have h_step_27875 : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [h_step_12550] at h_step_27875
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) h_step_27875
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [aux_sym_9599]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_step_44942).pow
    rw [h_step_12550, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ h_step_30304⟩
  obtain ⟨aux_sym_8460, h_step_49188, h_step_35256⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have h_step_11261 : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 h_step_44942).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ h_step_11261 ((aux_sym_1515 a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := h_step_55691 _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [h_step_49188]
      exact hL _ _ h_step_35256 (Ideal.pow_mem_pow h_step_44912 _)
    obtain ⟨c, x, h1, h2⟩ := h_step_55691 _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end aux_sym_9833.Field
