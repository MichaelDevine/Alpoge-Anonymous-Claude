import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10

namespace SchemesCurvesNs936

def sumDef_118 (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem sum_mem_lem_1828 (m : ℕ) (c : ℕ → ℕ) :
    sumDef_118 m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem matrix_linear_eq_lem_340 (m : ℕ) (c d : ℕ → ℕ) :
    sumDef_118 m (fun j => c j + d j) = sumDef_118 m c + sumDef_118 m d := by
  simp [sumDef_118, Nat.mul_add, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_1572 (m : ℕ) (c d : ℕ → ℕ) :
    sumDef_118 m (c + d) = sumDef_118 m c + sumDef_118 m d :=
  matrix_linear_eq_lem_340 m c d

theorem matrix_linear_eq_lem_1850 (m n : ℕ) (c : ℕ → ℕ) :
    sumDef_118 m (fun j => n * c j) = n * sumDef_118 m c := by
  simp [sumDef_118, Finset.mul_sum, Nat.mul_left_comm]

theorem matrix_linear_eq_lem_4670 (m n : ℕ) (c : ℕ → ℕ) :
    sumDef_118 m (n • c) = n * sumDef_118 m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, matrix_linear_eq_lem_1850]

theorem matrix_linear_eq_lem_580 (m i : ℕ) (hi : i ∈ Finset.range m) :
    sumDef_118 m (Pi.single i 1) = m - i := by
  rw [sum_mem_lem_1828, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem prod_mem_lem_234 {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section h_step_hyp_62532

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def idealProdIdealDef (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, idealAbsDef_12 k j J ^ c j

theorem prod_mem_of_ideal_lem_2 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    idealProdIdealDef k J m c = ∏ j ∈ Finset.range m, idealAbsDef_12 k j J ^ c j := rfl

theorem matrix_linear_eq_of_ideal_lem_8 (J : Ideal S) (m : ℕ) :
    idealProdIdealDef k J m (fun _ => 0) = ⊤ := by
  simp [prod_mem_of_ideal_lem_2, Ideal.one_eq_top]

theorem matrix_linear_eq_of_ideal_lem_38 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    idealProdIdealDef k J m c * idealProdIdealDef k J m d = idealProdIdealDef k J m (fun j => c j + d j) := by
  rw [prod_mem_of_ideal_lem_2, prod_mem_of_ideal_lem_2, prod_mem_of_ideal_lem_2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem matrix_linear_eq_of_ideal_lem_70 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    idealProdIdealDef k J m c * idealProdIdealDef k J m d = idealProdIdealDef k J m (c + d) :=
  matrix_linear_eq_of_ideal_lem_38 k J m c d

private theorem prod_mem_of_ideal_lem_10 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, idealAbsDef_12 k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, idealAbsDef_12 k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem matrix_linear_eq_of_ideal_lem_96 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    idealProdIdealDef k J m c ^ n = idealProdIdealDef k J m (fun j => n * c j) := by
  rw [prod_mem_of_ideal_lem_2, prod_mem_of_ideal_lem_2]
  exact prod_mem_of_ideal_lem_10 k J m n c

theorem matrix_linear_eq_of_ideal_lem_78 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    idealProdIdealDef k J m c ^ n = idealProdIdealDef k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, matrix_linear_eq_of_ideal_lem_96]

theorem matrix_linear_eq_of_ideal_lem_20 (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    idealProdIdealDef k J m (Pi.single i 1) = idealAbsDef_12 k i J := by
  rw [prod_mem_of_ideal_lem_2, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def IsIdealIdealLePred (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ sumDef_118 m c, idealProdIdealDef k J m c

theorem matrix_linear_le_of_ideal_lem_26 (J : Ideal S) (m s : ℕ) :
    IsIdealIdealLePred k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ sumDef_118 m c, idealProdIdealDef k J m c := rfl

theorem matrix_linear_le_of_ideal_lem_16 (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ sumDef_118 m c) : idealProdIdealDef k J m c ≤ IsIdealIdealLePred k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem matrix_linear_le_of_ideal_lem_44 (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    IsIdealIdealLePred k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ sumDef_118 m c → idealProdIdealDef k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (matrix_linear_le_of_ideal_lem_16 k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem ideal_le_lem_100 (J : Ideal S) (m : ℕ) : IsIdealIdealLePred k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← matrix_linear_eq_of_ideal_lem_8 k J m]
  exact matrix_linear_le_of_ideal_lem_16 k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem matrix_linear_le_of_ideal_lem_24 (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    IsIdealIdealLePred k J m t ≤ IsIdealIdealLePred k J m s := by
  rw [matrix_linear_le_of_ideal_lem_44]
  intro c hc
  exact matrix_linear_le_of_ideal_lem_16 k J m s c (le_trans h hc)

theorem matrix_linear_le_of_ideal_lem_46 (J : Ideal S) (m s t : ℕ) :
    IsIdealIdealLePred k J m s * IsIdealIdealLePred k J m t ≤ IsIdealIdealLePred k J m (s + t) := by
  rw [matrix_linear_le_of_ideal_lem_26, matrix_linear_le_of_ideal_lem_26, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [matrix_linear_eq_of_ideal_lem_38]
  refine matrix_linear_le_of_ideal_lem_16 k J m _ _ ?_
  rw [matrix_linear_eq_lem_340]
  exact Nat.add_le_add hc hd

private theorem matrix_linear_le_of_ideal_lem_10 {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem ideal_eq_lem_94 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : idealIdealDef_28 A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact ideal_eq_lem_376 A

private theorem matrix_linear_eq_lem_2642 (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (coeff_ne_zero_of_val_lem : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    sumDef_118 m c = sumDef_118 m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_step_hyp_56230 : sumDef_118 m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [sum_mem_lem_1828]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have h_step_hyp_52038 : sumDef_118 m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [sum_mem_lem_1828]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [coeff_ne_zero_of_val_lem j (Finset.ne_of_mem_erase hj)]
  rw [h_step_hyp_56230, h_step_hyp_52038, h3, ← hdi]
  ring

private theorem matrix_linear_eq_of_ideal_lem_28 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (coeff_ne_zero_of_val_lem : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    idealProdIdealDef A J m d = idealAbsDef_12 A i J * idealProdIdealDef A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have h_step_hyp_52038 : idealProdIdealDef A J m d
      = idealAbsDef_12 A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, idealAbsDef_12 A j J ^ d j := by
    rw [prod_mem_of_ideal_lem_2]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => idealAbsDef_12 A j J ^ d j) hmem).symm
  have h_step_hyp_56230 : idealProdIdealDef A J m c
      = idealAbsDef_12 A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, idealAbsDef_12 A j J ^ c j := by
    rw [prod_mem_of_ideal_lem_2]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => idealAbsDef_12 A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, idealAbsDef_12 A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, idealAbsDef_12 A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [coeff_ne_zero_of_val_lem j (Finset.ne_of_mem_erase hj)]
  rw [h_step_hyp_52038, h_step_hyp_56230, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem matrix_linear_le_of_ideal_lem_14 {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (coeff_ne_zero_of_val_lem : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ sumDef_118 m c) :
    idealAbsDef_12 A (i + 1) J * idealProdIdealDef A J m d ≤ IsIdealIdealLePred A J m s := by
  have hw : sumDef_118 m c = sumDef_118 m d + (m - i) :=
    matrix_linear_eq_lem_2642 m i hi c d coeff_ne_zero_of_val_lem hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | IsSumExistsPred28
  · have hmono : idealProdIdealDef A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = idealAbsDef_12 A (i + 1) J * idealProdIdealDef A J m d :=
      matrix_linear_eq_of_ideal_lem_28 J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : sumDef_118 m (fun j => if j = i + 1 then d j + 1 else d j)
        = sumDef_118 m d + (m - (i + 1)) :=
      matrix_linear_eq_lem_2642 m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (matrix_linear_le_of_ideal_lem_16 A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : idealAbsDef_12 A (i + 1) J * idealProdIdealDef A J m d ≤ idealProdIdealDef A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (matrix_linear_le_of_ideal_lem_16 A J m s d ?_)
    omega

private theorem ideal_prod_ne_lem {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (idealAbsDef_12 A (i + 1) J *
          ∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ d j) ≤ T) →
      B * idealIdealDef_28 A (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, ideal_eq_lem_94, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (schemes_curves_le_of_ideal_lem_148 A _ _)) ?_
      refine matrix_linear_le_of_ideal_lem_10 B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, ideal_eq_lem_94, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have polynomial_rings_eq_lem_774 : (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have norm_le_lem_540 : idealAbsDef_12 A n J ^ (if n = n then e else c n)
              = idealAbsDef_12 A n J ^ e := by simp
          have mvpoly_poly_tot_deg_le_lem_206 : (∏ j ∈ Finset.range (n + 1),
                idealAbsDef_12 A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j) *
                idealAbsDef_12 A n J ^ e := by
            rw [Finset.prod_range_succ, polynomial_rings_eq_lem_774, norm_le_lem_540]
          have hd : B * (idealAbsDef_12 A (n + 1) J *
              ((∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j) *
                idealAbsDef_12 A n J ^ e)) ≤ T := by
            rw [← mvpoly_poly_tot_deg_le_lem_206]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have core_arithmetic_exists_lem_630 : idealIdealDef_28 A (idealAbsDef_12 A n J ^ c n)
              ≤ idealAbsDef_12 A n J ^ e * idealAbsDef_12 A (n + 1) J := by
            rw [he, schemes_curves_eq_of_ideal_lem_148]
            exact schemes_curves_le_of_ideal_lem_100 A (idealAbsDef_12 A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl core_arithmetic_exists_lem_630)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (idealAbsDef_12 A n J ^ c n *
            idealIdealDef_28 A (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j))
            = (B * idealAbsDef_12 A n J ^ c n) *
              idealIdealDef_28 A (∏ j ∈ Finset.range n, idealAbsDef_12 A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * idealAbsDef_12 A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d coeff_ne_zero_of_val_lem hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d coeff_ne_zero_of_val_lem hdi
          rw [Finset.prod_range_succ, coeff_ne_zero_of_val_lem n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem matrix_linear_le_of_ideal_lem_6 (J : Ideal S) (m s : ℕ) :
    idealIdealDef_28 k (IsIdealIdealLePred k J m (s + 1)) ≤ IsIdealIdealLePred k J m s := by
  rw [matrix_linear_le_of_ideal_lem_26 k J m (s + 1)]
  refine (schemes_curves_le_of_ideal_lem_124 k _).trans (iSup_le ?_)
  intro c
  refine (schemes_curves_le_of_ideal_lem_124 k _).trans (iSup_le ?_)
  intro hc
  rw [prod_mem_of_ideal_lem_2]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine ideal_prod_ne_lem J (IsIdealIdealLePred k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact matrix_linear_le_of_ideal_lem_16 k J m s c (by omega)
  · intro i hi d coeff_ne_zero_of_val_lem hdi
    rw [one_mul]
    exact matrix_linear_le_of_ideal_lem_14 J m s i hi c d coeff_ne_zero_of_val_lem hdi hc

theorem matrix_linear_le_of_ideal_lem_72 (J : Ideal S) (m s j : ℕ) :
    idealAbsDef_12 k j (IsIdealIdealLePred k J m s) ≤ IsIdealIdealLePred k J m (s - j) := by
  induction j with
  | zero =>
      simp only [schemes_curves_eq_of_ideal_lem_372, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [schemes_curves_eq_of_ideal_lem_148]
      refine le_trans (ideal_mono_prop_lem k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, ideal_le_lem_100]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact matrix_linear_le_of_ideal_lem_6 k J m t

theorem matrix_linear_le_of_ideal_lem_66 (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    idealAbsDef_12 k (s - 1) (IsIdealIdealLePred k J m s) * idealIdealDef_28 k (IsIdealIdealLePred k J m s) ≤
      IsIdealIdealLePred k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : idealAbsDef_12 k (s - 1) (IsIdealIdealLePred k J m s) ≤ IsIdealIdealLePred k J m 1 := by
    have h := matrix_linear_le_of_ideal_lem_72 k J m s (s - 1)
    rwa [hss] at h
  have h2 : idealIdealDef_28 k (IsIdealIdealLePred k J m s) ≤ IsIdealIdealLePred k J m (s - 1) := by
    have h := matrix_linear_le_of_ideal_lem_72 k J m s 1
    rwa [schemes_curves_eq_of_ideal_lem_462] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := matrix_linear_le_of_ideal_lem_46 k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem matrix_linear_exists_lem_674 {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ sumDef_118 m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : sumDef_118 m c = 0 := by
    rw [sum_mem_lem_1828]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem matrix_linear_le_of_ideal_lem_58 (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    IsIdealIdealLePred k J m 1 ≤ idealAbsDef_12 k (m - 1) J := by
  rw [matrix_linear_le_of_ideal_lem_44]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := matrix_linear_exists_lem_674 hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (schemes_curves_le_of_ideal_lem_128 k hjm J)
  have hsplit : idealAbsDef_12 k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, idealAbsDef_12 k x J ^ c x =
      ∏ x ∈ Finset.range m, idealAbsDef_12 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => idealAbsDef_12 k x J ^ c x) hj
  rw [prod_mem_of_ideal_lem_2, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem matrix_linear_le_of_ideal_lem_4 (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * IsIdealIdealLePred k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ sumDef_118 m c → I * idealProdIdealDef k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (matrix_linear_le_of_ideal_lem_16 k J m s c hc)) h
  · intro h
    rw [matrix_linear_le_of_ideal_lem_26, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem ideal_le_lem_52 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealAbsDef_12 k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * idealProdIdealDef k J m c ≤ IsIdealIdealLePred k J m (sumDef_118 m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h_mem_hyp_2074 : Ideal.span {x ^ n} ≤ idealProdIdealDef k J m (n • Pi.single (m - 1) 1) := by
    rw [← matrix_linear_eq_of_ideal_lem_78, matrix_linear_eq_of_ideal_lem_20 k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono h_mem_hyp_2074 le_rfl) ?_
  rw [matrix_linear_eq_of_ideal_lem_70]
  refine matrix_linear_le_of_ideal_lem_16 k J m _ _ ?_
  rw [matrix_linear_eq_lem_1572, matrix_linear_eq_lem_4670, matrix_linear_eq_lem_580 m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem ideal_le_lem_94 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealAbsDef_12 k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * IsIdealIdealLePred k J m t ≤ IsIdealIdealLePred k J m (t + n) := by
  rw [matrix_linear_le_of_ideal_lem_4]
  intro c hc
  refine le_trans (ideal_le_lem_52 k J m hm hx n c) ?_
  exact matrix_linear_le_of_ideal_lem_24 k J m (Nat.add_le_add_right hc n)

private theorem matrix_linear_le_of_ideal_lem_32 (J : Ideal S) (m i : ℕ) :
    idealAbsDef_12 k i J ≤ IsIdealIdealLePred k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := matrix_linear_le_of_ideal_lem_16 k J m (m - i) (Pi.single i 1)
      (matrix_linear_eq_lem_580 m i hi).ge
    rwa [matrix_linear_eq_of_ideal_lem_20 k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, ideal_le_lem_100]
    exact le_top

private theorem matrix_linear_le_of_ideal_lem_18 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (witt_subspace_eq_zero_lem_174 : ∀ j ∈ Finset.range m, c j = 0) :
    idealIdealDef_28 k (idealProdIdealDef k J m c) ≤ IsIdealIdealLePred k J m (sumDef_118 m c - 1) := by
  have hw : sumDef_118 m c = 0 := by
    rw [sum_mem_lem_1828]
    exact Finset.sum_eq_zero fun j hj => by simp [witt_subspace_eq_zero_lem_174 j hj]
  have matrix_linear_le_lem_662 : sumDef_118 m c - 1 = 0 := by omega
  rw [matrix_linear_le_lem_662, ideal_le_lem_100]
  exact le_top

private theorem matrix_linear_eq_of_ideal_lem_86 (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    idealProdIdealDef k J m c
      = idealAbsDef_12 k i J * idealProdIdealDef k J m (fun j => if j = i then n else c j) := by
  have h_step_hyp_28952 : idealAbsDef_12 k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, idealAbsDef_12 k x J ^ c x
      = ∏ x ∈ Finset.range m, idealAbsDef_12 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => idealAbsDef_12 k x J ^ c x) hi
  have h_step_hyp_3796 : idealAbsDef_12 k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, idealAbsDef_12 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, idealAbsDef_12 k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => idealAbsDef_12 k x J ^ (if x = i then n else c x)) hi
  have h_integral_hyp_50 : ∏ x ∈ (Finset.range m).erase i,
        idealAbsDef_12 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, idealAbsDef_12 k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [prod_mem_of_ideal_lem_2, prod_mem_of_ideal_lem_2, ← h_step_hyp_28952, ← h_step_hyp_3796, h_integral_hyp_50, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem matrix_linear_eq_lem_9428 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    sumDef_118 m c = (m - i) + sumDef_118 m (fun j => if j = i then n else c j) := by
  have h_step_hyp_28952 : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have h_step_hyp_3796 : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have h_integral_hyp_50 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [sum_mem_lem_1828, sum_mem_lem_1828, ← h_step_hyp_28952, ← h_step_hyp_3796, h_integral_hyp_50, hif, hn]
  generalize m - i = a
  ring

private theorem sum_mem_lem_1704 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have h_step_hyp_28952 : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have h_step_hyp_3796 : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have h_integral_hyp_50 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← h_step_hyp_28952, ← h_step_hyp_3796, h_integral_hyp_50, hif, hn]
  exact add_right_comm n 1 _

private theorem matrix_linear_le_of_ideal_lem_64 (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : idealProdIdealDef k J m c = idealAbsDef_12 k i J * idealProdIdealDef k J m d)
    (hW : sumDef_118 m c = (m - i) + sumDef_118 m d)
    (hd : idealIdealDef_28 k (idealProdIdealDef k J m d) ≤ IsIdealIdealLePred k J m (sumDef_118 m d - 1)) :
    idealIdealDef_28 k (idealProdIdealDef k J m c) ≤ IsIdealIdealLePred k J m (sumDef_118 m c - 1) := by
  have core_arithmetic_eq_of_has_deriv_lem : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (schemes_curves_le_of_ideal_lem_148 k (idealAbsDef_12 k i J) (idealProdIdealDef k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (matrix_linear_le_of_ideal_lem_32 k J m i) hd) ?_
    refine le_trans (matrix_linear_le_of_ideal_lem_46 k J m (m - i) (sumDef_118 m d - 1)) ?_
    exact matrix_linear_le_of_ideal_lem_24 k J m (by omega)
  · rw [← schemes_curves_eq_of_ideal_lem_148 k i J]
    refine le_trans (Ideal.mul_mono
      (matrix_linear_le_of_ideal_lem_16 k J m (sumDef_118 m d) d le_rfl)
      (matrix_linear_le_of_ideal_lem_32 k J m (i + 1))) ?_
    refine le_trans (matrix_linear_le_of_ideal_lem_46 k J m (sumDef_118 m d) (m - (i + 1))) ?_
    exact matrix_linear_le_of_ideal_lem_24 k J m (by omega)

private theorem sum_le_of_ideal_lem (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      idealIdealDef_28 k (idealProdIdealDef k J m c) ≤ IsIdealIdealLePred k J m (sumDef_118 m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine matrix_linear_le_of_ideal_lem_18 k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases witt_subspace_eq_zero_lem_174 : ∀ j ∈ Finset.range m, c j = 0
      · exact matrix_linear_le_of_ideal_lem_18 k J m c witt_subspace_eq_zero_lem_174
      · push Not at witt_subspace_eq_zero_lem_174
        obtain ⟨i, hi, hci⟩ := witt_subspace_eq_zero_lem_174
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := sum_mem_lem_1704 m i n c hi hn
          omega
        exact matrix_linear_le_of_ideal_lem_64 k J m i c (fun j => if j = i then n else c j) hi
          (matrix_linear_eq_of_ideal_lem_86 k J m i n c hi hn)
          (matrix_linear_eq_lem_9428 m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem matrix_linear_le_of_ideal_lem_8 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    idealIdealDef_28 k (idealProdIdealDef k J m c) ≤ IsIdealIdealLePred k J m (sumDef_118 m c - 1) := by
  exact sum_le_of_ideal_lem k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem matrix_linear_mem_of_ideal_lem_72 {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← mvpoly_poly_coeff_eq_lem_106, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem matrix_linear_mem_of_ideal_lem_68 (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ idealAbsDef_12 R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ idealAbsDef_12 R n (IsIdealIdealLePred R J m s)) :
    x ^ p * g ∈ IsIdealIdealLePred R J m ((s - n) + p) := by
  have hg' : g ∈ IsIdealIdealLePred R J m (s - n) := matrix_linear_le_of_ideal_lem_72 R J m s n hg
  exact ideal_le_lem_94 R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem matrix_linear_mem_of_ideal_lem_56 (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ idealAbsDef_12 R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ idealAbsDef_12 R n (IsIdealIdealLePred R J m s) →
      x ^ n * g ∈ idealIdealDef_28 R (IsIdealIdealLePred R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ IsIdealIdealLePred R J m ((s - n) + n) :=
        matrix_linear_mem_of_ideal_lem_68 R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact schemes_curves_le_of_ideal_lem_54 R _ (matrix_linear_le_of_ideal_lem_24 R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ IsIdealIdealLePred R J m ((s - n) + (n + 1)) :=
        matrix_linear_mem_of_ideal_lem_68 R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ IsIdealIdealLePred R J m (s + 1) :=
        matrix_linear_le_of_ideal_lem_24 R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ idealIdealDef_28 R (IsIdealIdealLePred R J m (s + 1)) :=
        schemes_curves_mem_of_ideal_lem_52 R (IsIdealIdealLePred R J m (s + 1)) δ h3
      have h5 : δ g ∈ idealAbsDef_12 R (n + 1) (IsIdealIdealLePred R J m s) := by
        rw [schemes_curves_eq_of_ideal_lem_148]
        exact schemes_curves_mem_of_ideal_lem_52 R (idealAbsDef_12 R n (IsIdealIdealLePred R J m s)) δ hg
      have core_arithmetic_eq_lem_23628 : x ^ (n + 1) * δ g ∈ idealIdealDef_28 R (IsIdealIdealLePred R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have core_arithmetic_eq_lem_3242 : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have deriv_coeff_nat_deg_le_lem_6 := δ.leibniz_pow x (n + 1)
        rw [hδ] at deriv_coeff_nat_deg_le_lem_6
        simpa using deriv_coeff_nat_deg_le_lem_6
      have h_eq_hyp_322 : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, core_arithmetic_eq_lem_3242]
        simp only [smul_eq_mul]
        ring
      refine matrix_linear_mem_of_ideal_lem_72 n (idealIdealDef_28 R (IsIdealIdealLePred R J m (s + 1)))
        (x ^ n * g) ?_
      rw [h_eq_hyp_322]
      exact Submodule.sub_mem _ h4 core_arithmetic_eq_lem_23628

theorem matrix_linear_le_of_ideal_lem_30 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealAbsDef_12 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    IsIdealIdealLePred k J m s ≤ idealIdealDef_28 k (IsIdealIdealLePred k J m (s + 1)) := by
  intro g hg
  have h := matrix_linear_mem_of_ideal_lem_56 k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [schemes_curves_eq_of_ideal_lem_372]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem matrix_linear_le_of_ideal_lem (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealAbsDef_12 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    IsIdealIdealLePred k J m t ≤ idealAbsDef_12 k j (IsIdealIdealLePred k J m (t + j)) := by
  induction j with
  | zero =>
      have h : idealAbsDef_12 k 0 (IsIdealIdealLePred k J m (t + 0)) = IsIdealIdealLePred k J m t := by
        rw [Nat.add_zero, schemes_curves_eq_of_ideal_lem_372]
      exact h.ge
  | succ j ih =>
      have h1 : IsIdealIdealLePred k J m (t + j) ≤ idealIdealDef_28 k (IsIdealIdealLePred k J m (t + j + 1)) :=
        matrix_linear_le_of_ideal_lem_30 k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, schemes_curves_eq_of_ideal_lem_14, schemes_curves_eq_of_ideal_lem_462]
      exact le_trans ih (ideal_mono_prop_lem_2 k j h1)

theorem matrix_linear_eq_of_ideal_lem_2 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ idealAbsDef_12 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    idealAbsDef_12 k (s - 1) (IsIdealIdealLePred k J m s) = idealAbsDef_12 k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := matrix_linear_le_of_ideal_lem_72 k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (matrix_linear_le_of_ideal_lem_58 k J m hm)
  · have hw : (1 : ℕ) ≤ sumDef_118 m (Pi.single (m - 1) 1) := by
      rw [matrix_linear_eq_lem_580 m (m - 1) hmem]
      omega
    have h1 := matrix_linear_le_of_ideal_lem_16 k J m 1 (Pi.single (m - 1) 1) hw
    rw [matrix_linear_eq_of_ideal_lem_20 k J m (m - 1) hmem] at h1
    have h2 := matrix_linear_le_of_ideal_lem k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end h_step_hyp_62532

end SchemesCurvesNs936
