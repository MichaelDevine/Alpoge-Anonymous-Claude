import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem core_arithmetic_prop_lem_3010 {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : IsCoeffLePred16 S k M y) (hM : M' ≤ M) :
    IsCoeffLePred16 S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem core_arithmetic_eq_lem_11776 {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : ConvexMeasureNs78 S y) : IsCoeffLePred16 S k M y :=
  fun _ _ => h _

private theorem coeff_norm_abs_le_lem (S : Subring R) (n : ℤ) : ConvexMeasureNs78 (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem core_arithmetic_prop_lem_142 {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem coprime_le_lem_8 (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem core_arithmetic_prop_of_coprime_lem_2 (hrel : ArtinGaloisNs24) (h_step_hyp_18170 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) (h_step_hyp_36306 : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : ConvexMeasureNs78 (S : Set R) y) (h_step_hyp_3496 : IsCoeffLePred16 (S : Set R) b (a * b) z) : ConvexMeasureNs78 (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_step_hyp_36306 hzC
  have h_step_hyp_40776 := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (core_arithmetic_eq_lem_11776 hyS) h_step_hyp_3496
  exact h_step_hyp_18170 R S a b y z F ha hu hy hz hF h_step_hyp_40776 hyS

private theorem coprime_lt_lem_12 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem CoreArithmeticNs114.computable_exists_lem_38 (hrel : ArtinGaloisNs24) (h_step_hyp_18170 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : CoreArithmeticNs2430 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.CoreArithmeticModelNs) {y : ℕ → R⸨X⸩}
    (hy : CoreArithmeticNs114 g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → ConvexMeasureNs78 (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact coeff_norm_abs_le_lem S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        core_arithmetic_prop_lem_142 hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (coprime_le_lem_8 g))
      refine core_arithmetic_prop_of_coprime_lem_2 hrel h_step_hyp_18170 hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprime_lt_lem_12 _
      · refine core_arithmetic_prop_lem_3010 (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem CoreArithmeticNs114.convex_measure_eq_lem_5804 (hrel : ArtinGaloisNs24) (h_step_hyp_18170 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : CoreArithmeticNs2430 R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.CoreArithmeticModelNs) {y : ℕ → R⸨X⸩}
    (hy : CoreArithmeticNs114 g C.ring y) (h_step_hyp_4652 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : IsCoeffLePred16 (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : ConvexMeasureNs78 (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have h_mem_hyp_1420 := h_step_hyp_4652 (2 * g + 1) ⟨by omega, by omega⟩
  have hz : CoreArithmeticEchelonNs2 (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have h_step_hyp_3496 : IsCoeffLePred16 (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (h_mem_hyp_1420 _) ?_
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
    core_arithmetic_prop_lem_142 hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (coprime_le_lem_8 g))
  have h_le_hyp_14420 := core_arithmetic_prop_of_coprime_lem_2 hrel h_step_hyp_18170 hC (by omega) (by omega) (coprime_lt_lem_12 _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (h_step_hyp_4652 _ ⟨le_rfl, by omega⟩) h_step_hyp_3496
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (h_le_hyp_14420 n) (h_mem_hyp_1420 n)

private theorem coeff_eq_zero_lem_226 {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.card_le_of_prime_lem_16 := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.mvpoly_poly_submodule_exists_lem_28 l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem core_arithmetic_prop_lem_3496 (hbl : MatrixLinearNs1716) {S : Subring R} {g : ℕ} {C : CoreArithmeticNs2430 R g} (hg : 0 < g)
    (hC : C.CoreArithmeticModelNs)
    (hN : C.PolynomialRingsNs74) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j ≤ 4 * g + 1, ConvexMeasureNs78 (S : Set R) (C.f j)) : ∀ j, ConvexMeasureNs78 (S : Set R) (C.f j) := by
  obtain ⟨hsum, h_step_hyp_18768, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact polynomial_rings_le_of_mvpoly_poly_lem_152 j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have h_mem_hyp_4124 : m + 2 * g ∉ C.card_le_of_prime_lem_16 := fun h => by have := (hC.range _ h).2; omega
  have h_mem_hyp_942 : ConvexMeasureNs78 (S : Set R) (C.f m) := ih m (by omega)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have h_step_hyp_38020 : ConvexMeasureNs78 (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact h_mem_hyp_942 _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have h_mvpoly_poly_hyp_58 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have h_abs_hyp_36 : ∀ l : ℕ, ConvexMeasureNs78 (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.card_le_of_prime_lem_16
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.mvpoly_poly_submodule_exists_lem_28 _ h_mem_hyp_4124 l hlg]
      refine S.sub_mem ?_ (h_step_hyp_38020 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : CoreArithmeticEchelonNs2 m (C.f m) := h_step_hyp_18768 m (by omega)
      have hj' : CoreArithmeticEchelonNs2 (m + 2 * g) (C.f (m + 2 * g)) := h_step_hyp_18768 _ (by omega)
      have witt_subspace_eq_zero_lem_174 : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, mvpoly_poly_tot_deg_le_lem_206]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [witt_subspace_eq_zero_lem_174, zero_mul]
      exact S.zero_mem
  have h_tot_deg_le_hyp_12 : ConvexMeasureNs78 (S : Set R) d := by
    rw [(hsum d).mp h_mvpoly_poly_hyp_58]
    refine finsum_induction (fun x => ConvexMeasureNs78 (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) h_abs_hyp_36
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (h_tot_deg_le_hyp_12 n) (h_step_hyp_38020 n)

theorem core_arithmetic_eq_lem_7772 : IsCoreArithmeticEqPred1942 := by
  intro hbl hrel h_step_hyp_18170 R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨CoreArithmeticNs114.computable_exists_lem_38 hrel h_step_hyp_18170 hg hS hC hy hyS, fun h hh h0 hW =>
    CoreArithmeticNs114.convex_measure_eq_lem_5804 hrel h_step_hyp_18170 hg hS hC hy (CoreArithmeticNs114.computable_exists_lem_38 hrel h_step_hyp_18170 hg hS hC hy hyS) hh h0 hW⟩,
    fun hN prod_prop_lem => ?_⟩
  have h_step_hyp_18768 := (hbl R g C hC).2.1
  have hy : CoreArithmeticNs114 g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_step_hyp_18768 j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ matrixLinearDef_1230 g := by
      simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact prod_prop_lem _ hp
  have hmid := CoreArithmeticNs114.computable_exists_lem_38 hrel h_step_hyp_18170 hg hS hC hy hyS
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j ≤ 4 * g + 1, ConvexMeasureNs78 (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine CoreArithmeticNs114.convex_measure_eq_lem_5804 hrel h_step_hyp_18170 hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => coeff_eq_zero_lem_226 hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ matrixLinearDef_1230 g := by
      simp only [matrixLinearDef_1230, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := prod_prop_lem _ hp
    dsimp only [CoreArithmeticNs2430.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact core_arithmetic_prop_lem_3496 hbl hg hC hN polynomial_rings_le_of_mvpoly_poly_lem_152 j (w - j)

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
