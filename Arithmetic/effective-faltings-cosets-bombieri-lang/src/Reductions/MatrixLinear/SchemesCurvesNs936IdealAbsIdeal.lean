import Mathlib

namespace SchemesCurvesNs936

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

noncomputable def IsIdealAbsIdealIffPred4 (I : Ideal R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ n})

theorem ideal_iff_lem_92 (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ IsIdealAbsIdealIffPred4 I ↔ I ≤ IsLocalRing.maximalIdeal R ^ n := by
  have h_step_hyp_50860 : IsIdealAbsIdealIffPred4 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hI
    rw [h_step_hyp_50860] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hI
      rw [pow_zero, Ideal.one_eq_top]
      exact le_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro x ⟨k, hk, rfl⟩
      have hk' : I ≤ IsLocalRing.maximalIdeal R ^ k := hk
      have matrix_linear_eq_lem_14132 : k < n := by
        by_contra matrix_linear_eq_lem_14132
        push Not at matrix_linear_eq_lem_14132
        exact hI (le_trans hk' (Ideal.pow_le_pow_right matrix_linear_eq_lem_14132))
      have core_arithmetic_eq_lem_1694 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast core_arithmetic_eq_lem_1694
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_step_hyp_50860]
    exact le_sSup ⟨n, h, rfl⟩

theorem ideal_le_lem_34 (I : Ideal R) :
    IsIdealAbsIdealIffPred4 I = ⊤ ↔ ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n := by
  constructor
  · intro h n
    rw [← ideal_iff_lem_92, h]
    exact le_top
  · intro h
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (ideal_iff_lem_92 I n).mpr (h n)

theorem ideal_iff_lem_72 (I : Ideal R) :
    1 ≤ IsIdealAbsIdealIffPred4 I ↔ I ≤ IsLocalRing.maximalIdeal R := by
  have h := ideal_iff_lem_92 I 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem matrix_linear_iff_of_ideal_lem_24 (I : Ideal R) :
    1 ≤ IsIdealAbsIdealIffPred4 I ↔ I ≠ ⊤ := by
  rw [ideal_iff_lem_72]
  constructor
  · intro h hI
    rw [hI] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp h)
  · intro h
    exact IsLocalRing.le_maximalIdeal h

theorem ideal_iff_lem_52 (I : Ideal R) :
    IsIdealAbsIdealIffPred4 I = 0 ↔ ¬ I ≤ IsLocalRing.maximalIdeal R := by
  rw [← ideal_iff_lem_72, not_le, Order.lt_one_iff]

theorem ideal_eq_zero_lem_22 : IsIdealAbsIdealIffPred4 (⊤ : Ideal R) = 0 := by
  by_contra h
  have h1 : (1 : ℕ∞) ≤ IsIdealAbsIdealIffPred4 (⊤ : Ideal R) := by
    rw [Order.one_le_iff_ne_zero]
    exact h
  rw [matrix_linear_iff_of_ideal_lem_24] at h1
  exact h1 rfl

theorem ideal_iff_lem_74 : IsIdealAbsIdealIffPred4 (⊥ : Ideal R) = ⊤ := by
  rw [ideal_le_lem_34]
  intro n
  exact bot_le

theorem matrix_linear_iff_of_ideal_lem_8 [IsNoetherianRing R] (I : Ideal R) :
    IsIdealAbsIdealIffPred4 I = ⊤ ↔ I = ⊥ := by
  rw [ideal_le_lem_34]
  constructor
  · intro h
    have hle : I ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := le_iInf h
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · rintro rfl n
    exact bot_le

theorem matrix_linear_ne_of_ideal_lem [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    IsIdealAbsIdealIffPred4 I ≠ ⊤ := by
  intro h
  rw [ideal_le_lem_34] at h
  have key : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hle : I ≤ ⊥ := by
    rw [← key]
    exact le_iInf h
  exact hI (le_bot_iff.mp hle)

theorem matrix_linear_eq_of_ideal_lem_34 [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, IsIdealAbsIdealIffPred4 I = (n : ℕ∞) := by
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact (maximalIdeal.isMaximal R).ne_top
  have coeff_ne_zero_of_val_lem : IsIdealAbsIdealIffPred4 I ≠ ⊤ := by
    intro htop
    rw [ideal_le_lem_34] at htop
    have hle : I ≤ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := le_iInf htop
    rw [hbot, le_bot_iff] at hle
    exact hI hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
  exact ⟨n, hn.symm⟩

theorem ideal_abs_le_lem {I J : Ideal R} (h : I ≤ J) : IsIdealAbsIdealIffPred4 J ≤ IsIdealAbsIdealIffPred4 I := by
  have hI : IsIdealAbsIdealIffPred4 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  have matrix_eq_zero_lem_168 : IsIdealAbsIdealIffPred4 J
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | J ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  rw [hI, matrix_eq_zero_lem_168]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  have hn' : I ≤ IsLocalRing.maximalIdeal R ^ n := le_trans h hn
  exact le_sSup ⟨n, hn', rfl⟩

theorem ideal_eq_lem_282 : Antitone (fun I : Ideal R => IsIdealAbsIdealIffPred4 I) := by
  intro I J h
  exact ideal_abs_le_lem h

theorem matrix_linear_eq_of_ideal_lem_58 (I J : Ideal R) :
    IsIdealAbsIdealIffPred4 (I ⊔ J) = min (IsIdealAbsIdealIffPred4 I) (IsIdealAbsIdealIffPred4 J) := by
  apply le_antisymm
  · exact le_min (ideal_abs_le_lem (le_sup_left : I ≤ I ⊔ J))
      (ideal_abs_le_lem (le_sup_right : J ≤ I ⊔ J))
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [le_min_iff] at hn
    rw [ideal_iff_lem_92]
    exact sup_le ((ideal_iff_lem_92 I n).mp hn.1) ((ideal_iff_lem_92 J n).mp hn.2)

private theorem matrix_linear_le_lem_244 {a b c : ℕ∞}
    (h : ∀ m n : ℕ, (m : ℕ∞) ≤ a → (n : ℕ∞) ≤ b → ((m + n : ℕ) : ℕ∞) ≤ c) : a + b ≤ c := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h n 0 le_top (by simp)
      simpa using hn
    rw [hc]
    exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · have hc : c = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      have hn := h 0 n (by simp) le_top
      simpa using hn
    rw [hc]
    exact le_top
  lift a to ℕ using ha
  lift b to ℕ using hb
  have hab := h a b le_rfl le_rfl
  simpa using hab

theorem matrix_linear_le_of_ideal_lem_50 (I J : Ideal R) :
    IsIdealAbsIdealIffPred4 I + IsIdealAbsIdealIffPred4 J ≤ IsIdealAbsIdealIffPred4 (I * J) := by
  refine matrix_linear_le_lem_244 (fun m n hm hn => ?_)
  rw [ideal_iff_lem_92] at hm hn ⊢
  rw [pow_add]
  exact Ideal.mul_mono hm hn

theorem matrix_linear_le_of_ideal_lem_68 (I : Ideal R) (c : ℕ) :
    (c : ℕ∞) * IsIdealAbsIdealIffPred4 I ≤ IsIdealAbsIdealIffPred4 (I ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_mul]
    exact zero_le
  · have hc1 : 1 ≤ c := hc
    rcases eq_or_ne (IsIdealAbsIdealIffPred4 I) ⊤ with hI | hI
    · have h_step_hyp_18658 : ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n :=
        (ideal_le_lem_34 I).mp hI
      have htop : IsIdealAbsIdealIffPred4 (I ^ c) = ⊤ := by
        rw [ideal_le_lem_34]
        intro n
        have h1 : I ^ c ≤ I ^ 1 := Ideal.pow_le_pow_right hc1
        rw [pow_one] at h1
        exact le_trans h1 (h_step_hyp_18658 n)
      rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hI
      have h_step_hyp_24176 : I ≤ IsLocalRing.maximalIdeal R ^ k := (ideal_iff_lem_92 I k).mp hk.le
      rw [← hk, ← Nat.cast_mul, ideal_iff_lem_92]
      calc I ^ c ≤ (IsLocalRing.maximalIdeal R ^ k) ^ c :=
            Ideal.pow_right_mono h_step_hyp_24176 c
        _ = IsLocalRing.maximalIdeal R ^ (c * k) := by rw [← pow_mul, mul_comm k c]

private theorem ideal_le_lem_78 (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (n : ℕ) :
    ((IsLocalRing.maximalIdeal R) ^ n).map f ≤ (IsLocalRing.maximalIdeal S) ^ n := by
  induction n with
  | zero =>
      have hS : (IsLocalRing.maximalIdeal S) ^ 0 = (⊤ : Ideal S) := by
        rw [pow_zero, Ideal.one_eq_top]
      rw [hS]
      exact le_top
  | succ n ih =>
      rw [pow_succ, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mono ih hf

theorem matrix_linear_le_of_ideal_lem_56 (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (I : Ideal R) :
    IsIdealAbsIdealIffPred4 I ≤ IsIdealAbsIdealIffPred4 (I.map f) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
  rw [ideal_iff_lem_92] at hn ⊢
  exact le_trans (Ideal.map_mono hn) (ideal_le_lem_78 f hf n)

noncomputable def IsIdealAbsIffPred (x : R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ n})

theorem ideal_iff_lem_40 (x : R) (n : ℕ) :
    (n : ℕ∞) ≤ IsIdealAbsIffPred x ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have h_step_hyp_50860 : IsIdealAbsIffPred x
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hx
    rw [h_step_hyp_50860] at h
    have hn : n ≠ 0 := by
      rintro rfl
      apply hx
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    have hsup : sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k})
        ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro y ⟨k, hk, rfl⟩
      have hk' : x ∈ IsLocalRing.maximalIdeal R ^ k := hk
      have matrix_linear_eq_lem_14132 : k < n := by
        by_contra matrix_linear_eq_lem_14132
        push Not at matrix_linear_eq_lem_14132
        exact hx ((Ideal.pow_le_pow_right matrix_linear_eq_lem_14132) hk')
      have core_arithmetic_eq_lem_1694 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast core_arithmetic_eq_lem_1694
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_step_hyp_50860]
    exact le_sSup ⟨n, h, rfl⟩

theorem ideal_abs_mem_lem_8 : IsIdealAbsIffPred (0 : R) = ⊤ := by
  have h_step_hyp_50860 : IsIdealAbsIffPred (0 : R)
      = sSup ((fun n : ℕ => (n : ℕ∞)) ''
        {n : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ n}) := rfl
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hmem : n ∈ {k : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ k} := by
    simp only [Set.mem_ofPred_eq]
    exact Submodule.zero_mem _
  rw [h_step_hyp_50860]
  exact le_sSup ⟨n, hmem, rfl⟩

theorem matrix_linear_eq_zero_lem_1690 : IsIdealAbsIffPred (1 : R) = 0 := by
  have h := ideal_iff_lem_40 (1 : R) 1
  rw [Nat.cast_one, pow_one] at h
  have hx : (1 : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal R)).mpr hmem)
  have hnot : ¬ ((1 : ℕ∞) ≤ IsIdealAbsIffPred (1 : R)) := fun hle => hx (h.mp hle)
  exact Order.lt_one_iff.mp (not_le.mp hnot)

theorem matrix_linear_prop_of_ideal_lem_6 (I : Ideal R) :
    IsIdealAbsIdealIffPred4 I = ⨅ x : I, IsIdealAbsIffPred (x : R) := by
  apply le_antisymm
  · refine le_iInf (fun x => ?_)
    refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [ideal_iff_lem_92] at hn
    rw [ideal_iff_lem_40]
    exact hn x.2
  · refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [ideal_iff_lem_92]
    intro y hy
    have h : (n : ℕ∞) ≤ IsIdealAbsIffPred ((⟨y, hy⟩ : I) : R) :=
      hn.trans (iInf_le (fun x : I => IsIdealAbsIffPred (x : R)) ⟨y, hy⟩)
    exact (ideal_iff_lem_40 y n).mp h

end SchemesCurvesNs936
