import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3

namespace AuxNs6572

def finsetSumDef_17 (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem finset_sum_eq_lem_144 (m : ℕ) (c : ℕ → ℕ) :
    finsetSumDef_17 m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem aux_eq_lem_414 (m : ℕ) (c d : ℕ → ℕ) :
    finsetSumDef_17 m (fun j => c j + d j) = finsetSumDef_17 m c + finsetSumDef_17 m d := by
  simp [finsetSumDef_17, Nat.mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_1961 (m : ℕ) (c d : ℕ → ℕ) :
    finsetSumDef_17 m (c + d) = finsetSumDef_17 m c + finsetSumDef_17 m d :=
  aux_eq_lem_414 m c d

theorem aux_eq_lem_2326 (m n : ℕ) (c : ℕ → ℕ) :
    finsetSumDef_17 m (fun j => n * c j) = n * finsetSumDef_17 m c := by
  simp [finsetSumDef_17, Finset.mul_sum, Nat.mul_left_comm]

theorem aux_eq_lem_5517 (m n : ℕ) (c : ℕ → ℕ) :
    finsetSumDef_17 m (n • c) = n * finsetSumDef_17 m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, aux_eq_lem_2326]

theorem eq_of_finset_lem_16 (m i : ℕ) (hi : i ∈ Finset.range m) :
    finsetSumDef_17 m (Pi.single i 1) = m - i := by
  rw [finset_sum_eq_lem_144, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem finset_list_eq_lem_5 {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section h_step_55368

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def idealFinsetProdDef_2 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, idealDef_43 k j J ^ c j

theorem finset_prod_eq_of_ideal_lem_2 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    idealFinsetProdDef_2 k J m c = ∏ j ∈ Finset.range m, idealDef_43 k j J ^ c j := rfl

theorem eq_of_ideal_lem_7 (J : Ideal S) (m : ℕ) :
    idealFinsetProdDef_2 k J m (fun _ => 0) = ⊤ := by
  simp [finset_prod_eq_of_ideal_lem_2, Ideal.one_eq_top]

theorem eq_of_ideal_lem_34 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    idealFinsetProdDef_2 k J m c * idealFinsetProdDef_2 k J m d = idealFinsetProdDef_2 k J m (fun j => c j + d j) := by
  rw [finset_prod_eq_of_ideal_lem_2, finset_prod_eq_of_ideal_lem_2, finset_prod_eq_of_ideal_lem_2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem eq_of_ideal_lem_77 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    idealFinsetProdDef_2 k J m c * idealFinsetProdDef_2 k J m d = idealFinsetProdDef_2 k J m (c + d) :=
  eq_of_ideal_lem_34 k J m c d

private theorem finset_prod_eq_of_ideal_lem_3 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, idealDef_43 k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, idealDef_43 k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem eq_of_ideal_lem_103 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    idealFinsetProdDef_2 k J m c ^ n = idealFinsetProdDef_2 k J m (fun j => n * c j) := by
  rw [finset_prod_eq_of_ideal_lem_2, finset_prod_eq_of_ideal_lem_2]
  exact finset_prod_eq_of_ideal_lem_3 k J m n c

theorem eq_of_ideal_lem_82 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    idealFinsetProdDef_2 k J m c ^ n = idealFinsetProdDef_2 k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, eq_of_ideal_lem_103]

theorem eq_of_ideal_finset_lem_2 (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    idealFinsetProdDef_2 k J m (Pi.single i 1) = idealDef_43 k i J := by
  rw [finset_prod_eq_of_ideal_lem_2, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def auxDef_710 (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ finsetSumDef_17 m c, idealFinsetProdDef_2 k J m c

theorem i_sup_le_of_ideal_lem_3 (J : Ideal S) (m s : ℕ) :
    auxDef_710 k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ finsetSumDef_17 m c, idealFinsetProdDef_2 k J m c := rfl

theorem le_of_ideal_lem_28 (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ finsetSumDef_17 m c) : idealFinsetProdDef_2 k J m c ≤ auxDef_710 k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem iff_of_ideal_lem_29 (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    auxDef_710 k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ finsetSumDef_17 m c → idealFinsetProdDef_2 k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (le_of_ideal_lem_28 k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem eq_of_ideal_lem_80 (J : Ideal S) (m : ℕ) : auxDef_710 k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← eq_of_ideal_lem_7 k J m]
  exact le_of_ideal_lem_28 k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem le_of_ideal_lem_44 (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    auxDef_710 k J m t ≤ auxDef_710 k J m s := by
  rw [iff_of_ideal_lem_29]
  intro c hc
  exact le_of_ideal_lem_28 k J m s c (le_trans h hc)

theorem le_of_ideal_lem_60 (J : Ideal S) (m s t : ℕ) :
    auxDef_710 k J m s * auxDef_710 k J m t ≤ auxDef_710 k J m (s + t) := by
  rw [i_sup_le_of_ideal_lem_3, i_sup_le_of_ideal_lem_3, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [eq_of_ideal_lem_34]
  refine le_of_ideal_lem_28 k J m _ _ ?_
  rw [aux_eq_lem_414]
  exact Nat.add_le_add hc hd

private theorem le_of_ideal_lem_13 {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem ideal_eq_lem_14 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : idealDef_67 A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact ideal_eq_lem_53 A

private theorem aux_eq_lem_3307 (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (aux_sym_8036 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    finsetSumDef_17 m c = finsetSumDef_17 m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_step_49778 : finsetSumDef_17 m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [finset_sum_eq_lem_144]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have h_step_46086 : finsetSumDef_17 m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [finset_sum_eq_lem_144]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [aux_sym_8036 j (Finset.ne_of_mem_erase hj)]
  rw [h_step_49778, h_step_46086, h3, ← hdi]
  ring

private theorem eq_of_ideal_lem_23 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (aux_sym_8036 : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    idealFinsetProdDef_2 A J m d = idealDef_43 A i J * idealFinsetProdDef_2 A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_step_46086 : idealFinsetProdDef_2 A J m d
      = idealDef_43 A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, idealDef_43 A j J ^ d j := by
    rw [finset_prod_eq_of_ideal_lem_2]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => idealDef_43 A j J ^ d j) hmem).symm
  have h_step_49778 : idealFinsetProdDef_2 A J m c
      = idealDef_43 A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, idealDef_43 A j J ^ c j := by
    rw [finset_prod_eq_of_ideal_lem_2]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => idealDef_43 A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, idealDef_43 A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, idealDef_43 A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [aux_sym_8036 j (Finset.ne_of_mem_erase hj)]
  rw [h_step_46086, h_step_49778, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem le_of_ideal_lem_21 {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (aux_sym_8036 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ finsetSumDef_17 m c) :
    idealDef_43 A (i + 1) J * idealFinsetProdDef_2 A J m d ≤ auxDef_710 A J m s := by
  have hw : finsetSumDef_17 m c = finsetSumDef_17 m d + (m - i) :=
    aux_eq_lem_3307 m i hi c d aux_sym_8036 hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | aux_sym_1561
  · have hmono : idealFinsetProdDef_2 A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = idealDef_43 A (i + 1) J * idealFinsetProdDef_2 A J m d :=
      eq_of_ideal_lem_23 J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : finsetSumDef_17 m (fun j => if j = i + 1 then d j + 1 else d j)
        = finsetSumDef_17 m d + (m - (i + 1)) :=
      aux_eq_lem_3307 m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (le_of_ideal_lem_28 A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : idealDef_43 A (i + 1) J * idealFinsetProdDef_2 A J m d ≤ idealFinsetProdDef_2 A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (le_of_ideal_lem_28 A J m s d ?_)
    omega

private theorem ideal_finset_le_lem {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (idealDef_43 A (i + 1) J *
          ∏ j ∈ Finset.range n, idealDef_43 A j J ^ d j) ≤ T) →
      B * idealDef_67 A (∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, ideal_eq_lem_14, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (le_of_ideal_lem_91 A _ _)) ?_
      refine le_of_ideal_lem_13 B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, ideal_eq_lem_14, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have aux_sym_1386 : (∏ j ∈ Finset.range n, idealDef_43 A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have aux_sym_5010 : idealDef_43 A n J ^ (if n = n then e else c n)
              = idealDef_43 A n J ^ e := by simp
          have aux_sym_8200 : (∏ j ∈ Finset.range (n + 1),
                idealDef_43 A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j) *
                idealDef_43 A n J ^ e := by
            rw [Finset.prod_range_succ, aux_sym_1386, aux_sym_5010]
          have hd : B * (idealDef_43 A (n + 1) J *
              ((∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j) *
                idealDef_43 A n J ^ e)) ≤ T := by
            rw [← aux_sym_8200]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have aux_sym_5024 : idealDef_67 A (idealDef_43 A n J ^ c n)
              ≤ idealDef_43 A n J ^ e * idealDef_43 A (n + 1) J := by
            rw [he, eq_of_ideal_lem_29]
            exact le_of_ideal_lem_70 A (idealDef_43 A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl aux_sym_5024)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (idealDef_43 A n J ^ c n *
            idealDef_67 A (∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j))
            = (B * idealDef_43 A n J ^ c n) *
              idealDef_67 A (∏ j ∈ Finset.range n, idealDef_43 A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * idealDef_43 A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d aux_sym_8036 hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d aux_sym_8036 hdi
          rw [Finset.prod_range_succ, aux_sym_8036 n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem le_of_ideal_lem_10 (J : Ideal S) (m s : ℕ) :
    idealDef_67 k (auxDef_710 k J m (s + 1)) ≤ auxDef_710 k J m s := by
  rw [i_sup_le_of_ideal_lem_3 k J m (s + 1)]
  refine (i_sup_le_of_ideal_lem_7 k _).trans (iSup_le ?_)
  intro c
  refine (i_sup_le_of_ideal_lem_7 k _).trans (iSup_le ?_)
  intro hc
  rw [finset_prod_eq_of_ideal_lem_2]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine ideal_finset_le_lem J (auxDef_710 k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact le_of_ideal_lem_28 k J m s c (by omega)
  · intro i hi d aux_sym_8036 hdi
    rw [one_mul]
    exact le_of_ideal_lem_21 J m s i hi c d aux_sym_8036 hdi hc

theorem le_of_ideal_lem_95 (J : Ideal S) (m s j : ℕ) :
    idealDef_43 k j (auxDef_710 k J m s) ≤ auxDef_710 k J m (s - j) := by
  induction j with
  | zero =>
      simp only [eq_of_ideal_lem_76, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [eq_of_ideal_lem_29]
      refine le_trans (aux_mono_lem_67 k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, eq_of_ideal_lem_80]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact le_of_ideal_lem_10 k J m t

theorem le_of_ideal_lem_83 (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    idealDef_43 k (s - 1) (auxDef_710 k J m s) * idealDef_67 k (auxDef_710 k J m s) ≤
      auxDef_710 k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : idealDef_43 k (s - 1) (auxDef_710 k J m s) ≤ auxDef_710 k J m 1 := by
    have h := le_of_ideal_lem_95 k J m s (s - 1)
    rwa [hss] at h
  have h2 : idealDef_67 k (auxDef_710 k J m s) ≤ auxDef_710 k J m (s - 1) := by
    have h := le_of_ideal_lem_95 k J m s 1
    rwa [eq_of_ideal_lem_96] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := le_of_ideal_lem_60 k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem finset_ne_zero_lem_12 {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ finsetSumDef_17 m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : finsetSumDef_17 m c = 0 := by
    rw [finset_sum_eq_lem_144]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem le_of_ideal_lem_71 (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    auxDef_710 k J m 1 ≤ idealDef_43 k (m - 1) J := by
  rw [iff_of_ideal_lem_29]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := finset_ne_zero_lem_12 hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (le_of_ideal_lem_86 k hjm J)
  have hsplit : idealDef_43 k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, idealDef_43 k x J ^ c x =
      ∏ x ∈ Finset.range m, idealDef_43 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => idealDef_43 k x J ^ c x) hj
  rw [finset_prod_eq_of_ideal_lem_2, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem iff_of_ideal_lem_4 (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * auxDef_710 k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ finsetSumDef_17 m c → I * idealFinsetProdDef_2 k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (le_of_ideal_lem_28 k J m s c hc)) h
  · intro h
    rw [i_sup_le_of_ideal_lem_3, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem ideal_le_lem_19 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealDef_43 k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * idealFinsetProdDef_2 k J m c ≤ auxDef_710 k J m (finsetSumDef_17 m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h_step_26873 : Ideal.span {x ^ n} ≤ idealFinsetProdDef_2 k J m (n • Pi.single (m - 1) 1) := by
    rw [← eq_of_ideal_lem_82, eq_of_ideal_finset_lem_2 k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono h_step_26873 le_rfl) ?_
  rw [eq_of_ideal_lem_77]
  refine le_of_ideal_lem_28 k J m _ _ ?_
  rw [aux_eq_lem_1961, aux_eq_lem_5517, eq_of_finset_lem_16 m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem ideal_le_lem_32 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealDef_43 k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * auxDef_710 k J m t ≤ auxDef_710 k J m (t + n) := by
  rw [iff_of_ideal_lem_4]
  intro c hc
  refine le_trans (ideal_le_lem_19 k J m hm hx n c) ?_
  exact le_of_ideal_lem_44 k J m (Nat.add_le_add_right hc n)

private theorem le_of_ideal_lem_47 (J : Ideal S) (m i : ℕ) :
    idealDef_43 k i J ≤ auxDef_710 k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := le_of_ideal_lem_28 k J m (m - i) (Pi.single i 1)
      (eq_of_finset_lem_16 m i hi).ge
    rwa [eq_of_ideal_finset_lem_2 k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, eq_of_ideal_lem_80]
    exact le_top

private theorem le_of_ideal_finset_lem_2 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (aux_sym_6647 : ∀ j ∈ Finset.range m, c j = 0) :
    idealDef_67 k (idealFinsetProdDef_2 k J m c) ≤ auxDef_710 k J m (finsetSumDef_17 m c - 1) := by
  have hw : finsetSumDef_17 m c = 0 := by
    rw [finset_sum_eq_lem_144]
    exact Finset.sum_eq_zero fun j hj => by simp [aux_sym_6647 j hj]
  have aux_sym_3145 : finsetSumDef_17 m c - 1 = 0 := by omega
  rw [aux_sym_3145, eq_of_ideal_lem_80]
  exact le_top

private theorem eq_of_ideal_finset_lem_7 (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    idealFinsetProdDef_2 k J m c
      = idealDef_43 k i J * idealFinsetProdDef_2 k J m (fun j => if j = i then n else c j) := by
  have h_step_25577 : idealDef_43 k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, idealDef_43 k x J ^ c x
      = ∏ x ∈ Finset.range m, idealDef_43 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => idealDef_43 k x J ^ c x) hi
  have h_step_3339 : idealDef_43 k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, idealDef_43 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, idealDef_43 k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => idealDef_43 k x J ^ (if x = i then n else c x)) hi
  have h_step_54194 : ∏ x ∈ (Finset.range m).erase i,
        idealDef_43 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, idealDef_43 k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [finset_prod_eq_of_ideal_lem_2, finset_prod_eq_of_ideal_lem_2, ← h_step_25577, ← h_step_3339, h_step_54194, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem eq_of_finset_lem_284 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    finsetSumDef_17 m c = (m - i) + finsetSumDef_17 m (fun j => if j = i then n else c j) := by
  have h_step_25577 : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have h_step_3339 : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have h_step_54194 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [finset_sum_eq_lem_144, finset_sum_eq_lem_144, ← h_step_25577, ← h_step_3339, h_step_54194, hif, hn]
  generalize m - i = a
  ring

private theorem finset_sum_eq_lem_136 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have h_step_25577 : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have h_step_3339 : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have h_step_54194 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← h_step_25577, ← h_step_3339, h_step_54194, hif, hn]
  exact add_right_comm n 1 _

private theorem le_of_ideal_finset_lem_6 (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : idealFinsetProdDef_2 k J m c = idealDef_43 k i J * idealFinsetProdDef_2 k J m d)
    (hW : finsetSumDef_17 m c = (m - i) + finsetSumDef_17 m d)
    (hd : idealDef_67 k (idealFinsetProdDef_2 k J m d) ≤ auxDef_710 k J m (finsetSumDef_17 m d - 1)) :
    idealDef_67 k (idealFinsetProdDef_2 k J m c) ≤ auxDef_710 k J m (finsetSumDef_17 m c - 1) := by
  have aux_sym_6739 : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (le_of_ideal_lem_91 k (idealDef_43 k i J) (idealFinsetProdDef_2 k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (le_of_ideal_lem_47 k J m i) hd) ?_
    refine le_trans (le_of_ideal_lem_60 k J m (m - i) (finsetSumDef_17 m d - 1)) ?_
    exact le_of_ideal_lem_44 k J m (by omega)
  · rw [← eq_of_ideal_lem_29 k i J]
    refine le_trans (Ideal.mul_mono
      (le_of_ideal_lem_28 k J m (finsetSumDef_17 m d) d le_rfl)
      (le_of_ideal_lem_47 k J m (i + 1))) ?_
    refine le_trans (le_of_ideal_lem_60 k J m (finsetSumDef_17 m d) (m - (i + 1))) ?_
    exact le_of_ideal_lem_44 k J m (by omega)

private theorem finset_sum_le_of_ideal_lem (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      idealDef_67 k (idealFinsetProdDef_2 k J m c) ≤ auxDef_710 k J m (finsetSumDef_17 m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine le_of_ideal_finset_lem_2 k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases aux_sym_6647 : ∀ j ∈ Finset.range m, c j = 0
      · exact le_of_ideal_finset_lem_2 k J m c aux_sym_6647
      · push Not at aux_sym_6647
        obtain ⟨i, hi, hci⟩ := aux_sym_6647
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := finset_sum_eq_lem_136 m i n c hi hn
          omega
        exact le_of_ideal_finset_lem_6 k J m i c (fun j => if j = i then n else c j) hi
          (eq_of_ideal_finset_lem_7 k J m i n c hi hn)
          (eq_of_finset_lem_284 m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem le_of_ideal_lem_12 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    idealDef_67 k (idealFinsetProdDef_2 k J m c) ≤ auxDef_710 k J m (finsetSumDef_17 m c - 1) := by
  exact finset_sum_le_of_ideal_lem k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem mem_of_ideal_lem_55 {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have aux_sym_5060 : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← aux_sym_5060, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem mem_of_ideal_lem_53 (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ idealDef_43 R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ idealDef_43 R n (auxDef_710 R J m s)) :
    x ^ p * g ∈ auxDef_710 R J m ((s - n) + p) := by
  have hg' : g ∈ auxDef_710 R J m (s - n) := le_of_ideal_lem_95 R J m s n hg
  exact ideal_le_lem_32 R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem le_of_derivation_ideal_lem_4 (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ idealDef_43 R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ idealDef_43 R n (auxDef_710 R J m s) →
      x ^ n * g ∈ idealDef_67 R (auxDef_710 R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ auxDef_710 R J m ((s - n) + n) :=
        mem_of_ideal_lem_53 R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact le_of_ideal_lem_43 R _ (le_of_ideal_lem_44 R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ auxDef_710 R J m ((s - n) + (n + 1)) :=
        mem_of_ideal_lem_53 R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ auxDef_710 R J m (s + 1) :=
        le_of_ideal_lem_44 R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ idealDef_67 R (auxDef_710 R J m (s + 1)) :=
        mem_of_derivation_ideal_lem_9 R (auxDef_710 R J m (s + 1)) δ h3
      have h5 : δ g ∈ idealDef_43 R (n + 1) (auxDef_710 R J m s) := by
        rw [eq_of_ideal_lem_29]
        exact mem_of_derivation_ideal_lem_9 R (idealDef_43 R n (auxDef_710 R J m s)) δ hg
      have aux_sym_10106 : x ^ (n + 1) * δ g ∈ idealDef_67 R (auxDef_710 R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have aux_sym_1538 : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have aux_sym_5406 := δ.leibniz_pow x (n + 1)
        rw [hδ] at aux_sym_5406
        simpa using aux_sym_5406
      have h_step_2030 : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, aux_sym_1538]
        simp only [smul_eq_mul]
        ring
      refine mem_of_ideal_lem_55 n (idealDef_67 R (auxDef_710 R J m (s + 1)))
        (x ^ n * g) ?_
      rw [h_step_2030]
      exact Submodule.sub_mem _ h4 aux_sym_10106

theorem le_of_derivation_ideal_lem_3 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealDef_43 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    auxDef_710 k J m s ≤ idealDef_67 k (auxDef_710 k J m (s + 1)) := by
  intro g hg
  have h := le_of_derivation_ideal_lem_4 k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [eq_of_ideal_lem_76]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem le_of_derivation_ideal_lem (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealDef_43 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    auxDef_710 k J m t ≤ idealDef_43 k j (auxDef_710 k J m (t + j)) := by
  induction j with
  | zero =>
      have h : idealDef_43 k 0 (auxDef_710 k J m (t + 0)) = auxDef_710 k J m t := by
        rw [Nat.add_zero, eq_of_ideal_lem_76]
      exact h.ge
  | succ j ih =>
      have h1 : auxDef_710 k J m (t + j) ≤ idealDef_67 k (auxDef_710 k J m (t + j + 1)) :=
        le_of_derivation_ideal_lem_3 k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, eq_of_ideal_lem_3, eq_of_ideal_lem_96]
      exact le_trans ih (ideal_mono_lem_2 k j h1)

theorem eq_of_derivation_ideal_lem (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealDef_43 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    idealDef_43 k (s - 1) (auxDef_710 k J m s) = idealDef_43 k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := le_of_ideal_lem_95 k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (le_of_ideal_lem_71 k J m hm)
  · have hw : (1 : ℕ) ≤ finsetSumDef_17 m (Pi.single (m - 1) 1) := by
      rw [eq_of_finset_lem_16 m (m - 1) hmem]
      omega
    have h1 := le_of_ideal_lem_28 k J m 1 (Pi.single (m - 1) 1) hw
    rw [eq_of_ideal_finset_lem_2 k J m (m - 1) hmem] at h1
    have h2 := le_of_derivation_ideal_lem k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end h_step_55368

end AuxNs6572
