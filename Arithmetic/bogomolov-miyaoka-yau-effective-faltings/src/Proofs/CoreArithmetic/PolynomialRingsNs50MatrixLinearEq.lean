import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open Arithmetic2.MilnorWood.Genus
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem matrix_linear_eq_of_coeff_lem_12 {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem core_arithmetic_iff_lem_610 {k : ℕ} {y : K⸨X⸩} :
    CoreArithmeticEchelonNs2 k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := matrix_linear_eq_of_coeff_lem_12 (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem core_arithmetic_prop_lem_2280 {a b : ℕ} {y z : K⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (hz : CoreArithmeticEchelonNs2 b z) :
    CoreArithmeticEchelonNs2 (a + b) (y * z) := by
  rw [core_arithmetic_iff_lem_610] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem coeff_abs_eq_lem_8 {a : ℕ} {y : K⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (n : ℕ) : CoreArithmeticEchelonNs2 (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (core_arithmetic_iff_lem_610 (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact core_arithmetic_prop_lem_2280 ih hy

private theorem coeff_eq_zero_lem_66 (k : ℕ) : CoreArithmeticEchelonNs2 k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem core_arithmetic_eq_zero_of_coeff_lem_2 (hB : MatrixLinearNs1716) {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem core_arithmetic_prop_lem_1644 (hE : MatrixLinearNs2088) {g : ℕ} (hg : 0 < g) {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    {T : K⸨X⸩} (hT : CoreArithmeticEchelonNs2 1 T) : T ∉ C.ring := by
  intro h_mem_hyp_672
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem h_mem_hyp_672 k, ?_⟩
    rw [((core_arithmetic_iff_lem_610.1 (coeff_abs_eq_lem_8 hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem core_arithmetic_not_lem_4 (hE : MatrixLinearNs2088) {g : ℕ} (hg : 0 < g) {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    (h_step_hyp_23802 : C.ArtinGaloisNs2700) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, deriv_coeff_nat_deg_le_lem_6⟩ := h_step_hyp_23802
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), deriv_coeff_nat_deg_le_lem_6 _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), deriv_coeff_nat_deg_le_lem_6 _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have val_fld_2864 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (core_arithmetic_iff_lem_610.1 hT).1
  have h_mem_hyp_1064 : T = c.1 := mul_left_cancel₀ val_fld_2864 hc'
  exact core_arithmetic_prop_lem_1644 hE hg hC hT (h_mem_hyp_1064 ▸ c.2)

private theorem core_arithmetic_eq_lem_7214 (hB : MatrixLinearNs1716) {g : ℕ} (hg : 0 < g) {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.PolynomialRingsNs74) (hdisc : ∀ p ∈ matrixLinearDef_1268 g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have h_norm_sum_le_hyp_2 : CoreArithmeticEchelonNs2 j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [h_norm_sum_le_hyp_2.2 n hlt, (coeff_eq_zero_lem_66 (K := K) j).2 n hlt, sub_zero]
    · rw [heq, h_norm_sum_le_hyp_2.1, (coeff_eq_zero_lem_66 (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ matrixLinearDef_1268 g := by
        simp only [matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra coeff_ne_zero_of_val_lem
  have core_arithmetic_exists_lem_828 : d ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have h_abs_hyp_36 : ∀ k ∈ Finset.range (2 * g), CoreArithmeticEchelonNs2 ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := core_arithmetic_prop_lem_2280 (coeff_abs_eq_lem_8 h_norm_sum_le_hyp_2 k) (coeff_abs_eq_lem_8 (coeff_eq_zero_lem_66 (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have h_le_hyp_1082 : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply matrix_linear_eq_of_coeff_lem_12
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (h_abs_hyp_36 k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (h_abs_hyp_36 k hk).2 m hm)
  have h_step_hyp_1212 : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [h_step_hyp_1212, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have h_le_hyp_3500 : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact core_arithmetic_exists_lem_828 (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have h_step_hyp_27410 : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul h_le_hyp_1082.1 core_arithmetic_exists_lem_828, h_le_hyp_1082.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := core_arithmetic_eq_zero_of_coeff_lem_2 hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h_step_hyp_27410))
  rw [hP] at h0
  exact mul_ne_zero h_le_hyp_1082.1 core_arithmetic_exists_lem_828 h0

private theorem core_arithmetic_prop_lem_1390 (hB : MatrixLinearNs1716) {g : ℕ} (hg : 0 < g) {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    (h_step_hyp_47216 : (small g : K) ≠ 0) (hN : C.PolynomialRingsNs74) (hdisc : ∀ p ∈ matrixLinearDef_1268 g, C.c p.1 p.2 = 0) : C.ArtinGaloisNs2700 := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply h_step_hyp_47216
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using coeff_eq_zero_lem_66 (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← core_arithmetic_eq_lem_7214 hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem core_arithmetic_prop_lem_1976 {g : ℕ} {C C' : CoreArithmeticNs2430 K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.MatrixLinearNs62 C' μ Φ)
    (h_step_hyp_23802 : C.ArtinGaloisNs2700) : C'.ArtinGaloisNs2700 := by
  obtain ⟨T, hT, deriv_coeff_nat_deg_le_lem_6⟩ := h_step_hyp_23802
  obtain ⟨hΦ, h_eq_hyp_6194⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← h_eq_hyp_6194]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, deriv_coeff_nat_deg_le_lem_6 j hj, rfl⟩

private theorem core_arithmetic_eq_lem_10464 {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem core_arithmetic_prop_lem_1032 (hB : MatrixLinearNs1716) {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {L : Type} [Field L] (ρ : K →+* L)
    (h_step_hyp_23802 : C.ArtinGaloisNs2700) : (C.map ρ).ArtinGaloisNs2700 := by
  obtain ⟨T, hT, deriv_coeff_nat_deg_le_lem_6⟩ := h_step_hyp_23802
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← core_arithmetic_eq_lem_10464]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (deriv_coeff_nat_deg_le_lem_6 j hj)

theorem core_arithmetic_eq_lem_8286 : IsCoreArithmeticEqPred1100 := by
  intro hS K _ g C hg hC
  exact ⟨core_arithmetic_not_lem_4 hS.val_fld_5536 hg hC,
    fun h_step_hyp_47216 hN hdisc => core_arithmetic_prop_lem_1390 hS.val_fld_5560 hg hC h_step_hyp_47216 hN hdisc,
    fun _ _ _ hI h_step_hyp_23802 => core_arithmetic_prop_lem_1976 hI h_step_hyp_23802,
    fun _ _ ρ h_step_hyp_23802 => core_arithmetic_prop_lem_1032 hS.val_fld_5560 hC ρ h_step_hyp_23802⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
