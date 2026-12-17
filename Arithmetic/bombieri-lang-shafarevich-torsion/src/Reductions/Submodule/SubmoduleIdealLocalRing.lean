import Mathlib

namespace AuxNs6572

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

noncomputable def aux_sym_8641 (I : Ideal R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ n})

theorem local_ring_iff_of_ideal_lem_4 (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ aux_sym_8641 I ↔ I ≤ IsLocalRing.maximalIdeal R ^ n := by
  have h_step_45035 : aux_sym_8641 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hI
    rw [h_step_45035] at h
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
      have aux_sym_11025 : k < n := by
        by_contra aux_sym_11025
        push Not at aux_sym_11025
        exact hI (le_trans hk' (Ideal.pow_le_pow_right aux_sym_11025))
      have aux_sym_969 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast aux_sym_969
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_step_45035]
    exact le_sSup ⟨n, h, rfl⟩

theorem local_ring_iff_of_ideal_lem (I : Ideal R) :
    aux_sym_8641 I = ⊤ ↔ ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n := by
  constructor
  · intro h n
    rw [← local_ring_iff_of_ideal_lem_4, h]
    exact le_top
  · intro h
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    exact (local_ring_iff_of_ideal_lem_4 I n).mpr (h n)

theorem local_ring_iff_of_ideal_lem_3 (I : Ideal R) :
    1 ≤ aux_sym_8641 I ↔ I ≤ IsLocalRing.maximalIdeal R := by
  have h := local_ring_iff_of_ideal_lem_4 I 1
  rw [Nat.cast_one, pow_one] at h
  exact h

theorem iff_of_ideal_lem_41 (I : Ideal R) :
    1 ≤ aux_sym_8641 I ↔ I ≠ ⊤ := by
  rw [local_ring_iff_of_ideal_lem_3]
  constructor
  · intro h hI
    rw [hI] at h
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp h)
  · intro h
    exact IsLocalRing.le_maximalIdeal h

theorem local_ring_iff_of_ideal_lem_2 (I : Ideal R) :
    aux_sym_8641 I = 0 ↔ ¬ I ≤ IsLocalRing.maximalIdeal R := by
  rw [← local_ring_iff_of_ideal_lem_3, not_le, Order.lt_one_iff]

theorem ideal_eq_zero_lem : aux_sym_8641 (⊤ : Ideal R) = 0 := by
  by_contra h
  have h1 : (1 : ℕ∞) ≤ aux_sym_8641 (⊤ : Ideal R) := by
    rw [Order.one_le_iff_ne_zero]
    exact h
  rw [iff_of_ideal_lem_41] at h1
  exact h1 rfl

theorem ideal_eq_lem_40 : aux_sym_8641 (⊥ : Ideal R) = ⊤ := by
  rw [local_ring_iff_of_ideal_lem]
  intro n
  exact bot_le

theorem iff_of_ideal_lem_10 [IsNoetherianRing R] (I : Ideal R) :
    aux_sym_8641 I = ⊤ ↔ I = ⊥ := by
  rw [local_ring_iff_of_ideal_lem]
  constructor
  · intro h
    have hle : I ≤ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := le_iInf h
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot] at hle
    exact le_bot_iff.mp hle
  · rintro rfl n
    exact bot_le

theorem ne_of_ideal_lem_10 [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    aux_sym_8641 I ≠ ⊤ := by
  intro h
  rw [local_ring_iff_of_ideal_lem] at h
  have key : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hle : I ≤ ⊥ := by
    rw [← key]
    exact le_iInf h
  exact hI (le_bot_iff.mp hle)

theorem eq_of_ideal_lem_31 [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ n : ℕ, aux_sym_8641 I = (n : ℕ∞) := by
  have hbot : (⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact (maximalIdeal.isMaximal R).ne_top
  have aux_sym_8036 : aux_sym_8641 I ≠ ⊤ := by
    intro htop
    rw [local_ring_iff_of_ideal_lem] at htop
    have hle : I ≤ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := le_iInf htop
    rw [hbot, le_bot_iff] at hle
    exact hI hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
  exact ⟨n, hn.symm⟩

theorem le_of_ideal_lem_14 {I J : Ideal R} (h : I ≤ J) : aux_sym_8641 J ≤ aux_sym_8641 I := by
  have hI : aux_sym_8641 I
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | I ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  have aux_sym_5952 : aux_sym_8641 J
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | J ≤ IsLocalRing.maximalIdeal R ^ k}) := rfl
  rw [hI, aux_sym_5952]
  apply sSup_le
  rintro x ⟨n, hn, rfl⟩
  have hn' : I ≤ IsLocalRing.maximalIdeal R ^ n := le_trans h hn
  exact le_sSup ⟨n, hn', rfl⟩

theorem ideal_lem_21 : Antitone (fun I : Ideal R => aux_sym_8641 I) := by
  intro I J h
  exact le_of_ideal_lem_14 h

theorem eq_of_ideal_lem_60 (I J : Ideal R) :
    aux_sym_8641 (I ⊔ J) = min (aux_sym_8641 I) (aux_sym_8641 J) := by
  apply le_antisymm
  · exact le_min (le_of_ideal_lem_14 (le_sup_left : I ≤ I ⊔ J))
      (le_of_ideal_lem_14 (le_sup_right : J ≤ I ⊔ J))
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [le_min_iff] at hn
    rw [local_ring_iff_of_ideal_lem_4]
    exact sup_le ((local_ring_iff_of_ideal_lem_4 I n).mp hn.1) ((local_ring_iff_of_ideal_lem_4 J n).mp hn.2)

private theorem aux_le_lem_999 {a b c : ℕ∞}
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

theorem le_of_ideal_lem_67 (I J : Ideal R) :
    aux_sym_8641 I + aux_sym_8641 J ≤ aux_sym_8641 (I * J) := by
  refine aux_le_lem_999 (fun m n hm hn => ?_)
  rw [local_ring_iff_of_ideal_lem_4] at hm hn ⊢
  rw [pow_add]
  exact Ideal.mul_mono hm hn

theorem le_of_ideal_lem_87 (I : Ideal R) (c : ℕ) :
    (c : ℕ∞) * aux_sym_8641 I ≤ aux_sym_8641 (I ^ c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.cast_zero, zero_mul]
    exact zero_le
  · have hc1 : 1 ≤ c := hc
    rcases eq_or_ne (aux_sym_8641 I) ⊤ with hI | hI
    · have h_step_16481 : ∀ n : ℕ, I ≤ IsLocalRing.maximalIdeal R ^ n :=
        (local_ring_iff_of_ideal_lem I).mp hI
      have htop : aux_sym_8641 (I ^ c) = ⊤ := by
        rw [local_ring_iff_of_ideal_lem]
        intro n
        have h1 : I ^ c ≤ I ^ 1 := Ideal.pow_le_pow_right hc1
        rw [pow_one] at h1
        exact le_trans h1 (h_step_16481 n)
      rw [htop]
      exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hI
      have h_step_21418 : I ≤ IsLocalRing.maximalIdeal R ^ k := (local_ring_iff_of_ideal_lem_4 I k).mp hk.le
      rw [← hk, ← Nat.cast_mul, local_ring_iff_of_ideal_lem_4]
      calc I ^ c ≤ (IsLocalRing.maximalIdeal R ^ k) ^ c :=
            Ideal.pow_right_mono h_step_21418 c
        _ = IsLocalRing.maximalIdeal R ^ (c * k) := by rw [← pow_mul, mul_comm k c]

private theorem local_ring_le_of_ring_hom_lem (f : R →+* S)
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

theorem le_of_ideal_local_ring_lem (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal S) (I : Ideal R) :
    aux_sym_8641 I ≤ aux_sym_8641 (I.map f) := by
  refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
  rw [local_ring_iff_of_ideal_lem_4] at hn ⊢
  exact le_trans (Ideal.map_mono hn) (local_ring_le_of_ring_hom_lem f hf n)

noncomputable def localRingDef_2 (x : R) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ n})

theorem local_ring_iff_lem_5 (x : R) (n : ℕ) :
    (n : ℕ∞) ≤ localRingDef_2 x ↔ x ∈ IsLocalRing.maximalIdeal R ^ n := by
  have h_step_45035 : localRingDef_2 x
      = sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | x ∈ IsLocalRing.maximalIdeal R ^ k}) := rfl
  constructor
  · intro h
    by_contra hx
    rw [h_step_45035] at h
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
      have aux_sym_11025 : k < n := by
        by_contra aux_sym_11025
        push Not at aux_sym_11025
        exact hx ((Ideal.pow_le_pow_right aux_sym_11025) hk')
      have aux_sym_969 : k ≤ n - 1 := by omega
      show (k : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)
      exact_mod_cast aux_sym_969
    have hcon : n ≤ n - 1 := by exact_mod_cast h.trans hsup
    omega
  · intro h
    rw [h_step_45035]
    exact le_sSup ⟨n, h, rfl⟩

theorem aux_eq_lem_13312 : localRingDef_2 (0 : R) = ⊤ := by
  have h_step_45035 : localRingDef_2 (0 : R)
      = sSup ((fun n : ℕ => (n : ℕ∞)) ''
        {n : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ n}) := rfl
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hmem : n ∈ {k : ℕ | (0 : R) ∈ IsLocalRing.maximalIdeal R ^ k} := by
    simp only [Set.mem_ofPred_eq]
    exact Submodule.zero_mem _
  rw [h_step_45035]
  exact le_sSup ⟨n, hmem, rfl⟩

theorem aux_eq_zero_lem_2134 : localRingDef_2 (1 : R) = 0 := by
  have h := local_ring_iff_lem_5 (1 : R) 1
  rw [Nat.cast_one, pow_one] at h
  have hx : (1 : R) ∉ IsLocalRing.maximalIdeal R := by
    intro hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal R)).mpr hmem)
  have hnot : ¬ ((1 : ℕ∞) ≤ localRingDef_2 (1 : R)) := fun hle => hx (h.mp hle)
  exact Order.lt_one_iff.mp (not_le.mp hnot)

theorem i_inf_eq_of_ideal_lem (I : Ideal R) :
    aux_sym_8641 I = ⨅ x : I, localRingDef_2 (x : R) := by
  apply le_antisymm
  · refine le_iInf (fun x => ?_)
    refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [local_ring_iff_of_ideal_lem_4] at hn
    rw [local_ring_iff_lem_5]
    exact hn x.2
  · refine ENat.forall_natCast_le_iff_le.mp (fun n hn => ?_)
    rw [local_ring_iff_of_ideal_lem_4]
    intro y hy
    have h : (n : ℕ∞) ≤ localRingDef_2 ((⟨y, hy⟩ : I) : R) :=
      hn.trans (iInf_le (fun x : I => localRingDef_2 (x : R)) ⟨y, hy⟩)
    exact (local_ring_iff_lem_5 y n).mp h

end AuxNs6572
