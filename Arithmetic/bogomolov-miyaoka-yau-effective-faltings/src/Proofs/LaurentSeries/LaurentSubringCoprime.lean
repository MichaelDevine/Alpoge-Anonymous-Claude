import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem of_laurent_lem_31 {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : laurentCoeffDef_5 S k M y) (hM : M' ≤ M) :
    laurentCoeffDef_5 S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem of_laurent_lem_18 {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : AuxNs381 S y) : laurentCoeffDef_5 S k M y :=
  fun _ _ => h _

private theorem aux_lem_1320 (S : Subring R) (n : ℤ) : AuxNs381 (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem of_subring_lem {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem aux_le_lem_5377 (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem of_laurent_subring_lem (hrel : AuxNs185) (h_step_16059 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : AuxStruct209 R g} (hC : C.AuxNs91) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) (h_step_32025 : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : AuxNs381 (S : Set R) y) (h_step_3067 : laurentCoeffDef_5 (S : Set R) b (a * b) z) : AuxNs381 (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_step_32025 hzC
  have h_step_36023 := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (of_laurent_lem_18 hyS) h_step_3067
  exact h_step_16059 R S a b y z F ha hu hy hz hF h_step_36023 hyS

private theorem coprime_lem_17 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem AuxNs232.aux_sym_7862 (hrel : AuxNs185) (h_step_16059 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : AuxStruct209 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.AuxNs91) {y : ℕ → R⸨X⸩}
    (hy : AuxNs232 g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → AuxNs381 (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact aux_lem_1320 S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        of_subring_lem hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (aux_le_lem_5377 g))
      refine of_laurent_subring_lem hrel h_step_16059 hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprime_lem_17 _
      · refine of_laurent_lem_31 (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem AuxNs232.aux_lem_25573 (hrel : AuxNs185) (h_step_16059 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : AuxStruct209 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.AuxNs91) {y : ℕ → R⸨X⸩}
    (hy : AuxNs232 g C.ring y) (h_step_4077 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : laurentCoeffDef_5 (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : AuxNs381 (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have h_step_17361 := h_step_4077 (2 * g + 1) ⟨by omega, by omega⟩
  have hz : AuxNs2916 (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have h_step_3067 : laurentCoeffDef_5 (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (h_step_17361 _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    of_subring_lem hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (aux_le_lem_5377 g))
  have h_step_52143 := of_laurent_subring_lem hrel h_step_16059 hC (by omega) (by omega) (coprime_lem_17 _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (h_step_4077 _ ⟨le_rfl, by omega⟩) h_step_3067
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (h_step_52143 n) (h_step_17361 n)

private theorem coeff_eq_zero_lem_40 {g : ℕ} {C : AuxStruct209 R g} (hC : C.AuxNs91) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.aux_sym_7455
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.aux_sym_7455 := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.aux_sym_8234 l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem of_subring_lem_24 (hbl : AuxNs4260) {S : Subring R} {g : ℕ} {C : AuxStruct209 R g} (hg : 0 < g)
    (hC : C.AuxNs91)
    (hN : C.AuxNs285) (aux_sym_8976 : ∀ j ≤ 4 * g + 1, AuxNs381 (S : Set R) (C.f j)) : ∀ j, AuxNs381 (S : Set R) (C.f j) := by
  obtain ⟨hsum, h_step_16576, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact aux_sym_8976 j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have h_step_52986 : m + 2 * g ∉ C.aux_sym_7455 := fun h => by have := (hC.range _ h).2; omega
  have h_step_11741 : AuxNs381 (S : Set R) (C.f m) := ih m (by omega)
  have aux_sym_8200 : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have h_step_33571 : AuxNs381 (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [aux_sym_8200]
    exact h_step_11741 _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have h_step_21744 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have h_step_12338 : ∀ l : ℕ, AuxNs381 (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.aux_sym_7455
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.aux_sym_8234 _ h_step_52986 l hlg]
      refine S.sub_mem ?_ (h_step_33571 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : AuxNs2916 m (C.f m) := h_step_16576 m (by omega)
      have hj' : AuxNs2916 (m + 2 * g) (C.f (m + 2 * g)) := h_step_16576 _ (by omega)
      have aux_sym_6647 : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, aux_sym_8200]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [aux_sym_6647, zero_mul]
      exact S.zero_mem
  have h_step_9116 : AuxNs381 (S : Set R) d := by
    rw [(hsum d).mp h_step_21744]
    refine finsum_induction (fun x => AuxNs381 (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) h_step_12338
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (h_step_9116 n) (h_step_33571 n)

theorem aux_lem_10005 : auxDef_9202 := by
  intro hbl hrel h_step_16059 R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨AuxNs232.aux_sym_7862 hrel h_step_16059 hg hS hC hy hyS, fun h hh h0 hW =>
    AuxNs232.aux_lem_25573 hrel h_step_16059 hg hS hC hy (AuxNs232.aux_sym_7862 hrel h_step_16059 hg hS hC hy hyS) hh h0 hW⟩,
    fun hN aux_sym_903 => ?_⟩
  have h_step_16576 := (hbl R g C hC).2.1
  have hy : AuxNs232 g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_step_16576 j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ aux_sym_8337 g := by
      simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact aux_sym_903 _ hp
  have hmid := AuxNs232.aux_sym_7862 hrel h_step_16059 hg hS hC hy hyS
  have aux_sym_8976 : ∀ j ≤ 4 * g + 1, AuxNs381 (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine AuxNs232.aux_lem_25573 hrel h_step_16059 hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => coeff_eq_zero_lem_40 hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ aux_sym_8337 g := by
      simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := aux_sym_903 _ hp
    dsimp only [AuxStruct209.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact of_subring_lem_24 hbl hg hC hN aux_sym_8976 j (w - j)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
