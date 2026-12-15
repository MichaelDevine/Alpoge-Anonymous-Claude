import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs1560
open Arithmetic2.MilnorWood.Genus
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem core_arithmetic_prop_lem_3404 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) {k : ℕ} {y : R⸨X⸩}
    (hy : CoreArithmeticEchelonNs2 k y) : CoreArithmeticEchelonNs2 k (Φ y) := by
  obtain ⟨h0, h1⟩ := hΦ (-(k : ℤ)) y hy.2
  refine ⟨?_, h0⟩
  rw [h1, hy.1]
  simp

private theorem coeff_eq_zero_lem_66 (k : ℕ) : CoreArithmeticEchelonNs2 k (single (-(k : ℤ)) (1 : R)) :=
  ⟨HahnSeries.coeff_single_same _ _, fun _ hn => HahnSeries.coeff_single_of_ne hn.ne⟩

private theorem core_arithmetic_eq_lem_904 (k : ℕ) : (single (-1 : ℤ) (1 : R)) ^ k = single (-(k : ℤ)) 1 := by
  rw [HahnSeries.single_pow]
  simp

private theorem coeff_le_lem (ρ : R →+* R') (n : ℤ) : (single n (1 : R)).map ρ = single n (1 : R') := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_eq_lem_704 {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (l : ℕ) {i : ℕ} (hi : 2 * g ≤ i) :
    (C.f l).coeff (-(i : ℤ)) = if i = l then 1 else 0 := by
  have hi' : i ∉ C.card_le_of_prime_lem_16 := fun h => by
    have := (hC.range i h).2
    omega
  by_cases hl : l ∈ C.card_le_of_prime_lem_16
  · have := (hC.range l hl).2
    rw [hC.zero l hl]
    simp [show i ≠ l by omega]
  · exact hC.mvpoly_poly_submodule_exists_lem_28 l hl i hi'

private def sumDef_436 {g : ℕ} (C : CoreArithmeticNs2430 R g) (j : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  C.f j + ∑ l ∈ Finset.range j, c l • C.f l

private theorem core_arithmetic_mem_lem_1040 {g : ℕ} (C : CoreArithmeticNs2430 R g) (j : ℕ) (c : ℕ → R) :
    sumDef_436 C j c ∈ C.ring := by
  have hf : ∀ l, C.f l ∈ C.ring := fun l => Algebra.subset_adjoin (Set.mem_range_self l)
  exact add_mem (hf j) (Subalgebra.sum_mem _ fun l _ => core_arithmetic_mem_lem_1086 _ _ (hf l))

private theorem core_arithmetic_prop_lem_1558 {g : ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {j : ℕ} (hj : 2 * g ≤ j)
    (c : ℕ → R) : CoreArithmeticEchelonNs2 j (sumDef_436 C j c) := by
  have key : ∀ i : ℕ, j ≤ i → (sumDef_436 C j c).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro i hi
    simp only [sumDef_436, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [coeff_eq_lem_704 hC j (by omega), Finset.sum_eq_zero, add_zero]
    intro l hl
    have : i ≠ l := by simp at hl; omega
    rw [coeff_eq_lem_704 hC l (by omega)]
    simp [this]
  refine ⟨by simpa using key j le_rfl, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [key i (by omega)]
  simp only [ite_eq_right_iff]
  omega

private theorem core_arithmetic_eq_lem_6104 {g : ℕ} (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (j : ℕ) (c : ℕ → R) :
    (sumDef_436 C j c).map ρ = sumDef_436 (C.map ρ) j (fun l => ρ (c l)) := by
  ext n
  simp [sumDef_436, CoreArithmeticNs2430.map, HahnSeries.coeff_sum, map_sum]

theorem ideal_exists_lem_14 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) {O : Type} [CommRing O]
    [IsLocalRing O] {g n : ℕ} {D : SchemesCurvesNs12 O g n} (hg : 0 < g) (h_step_hyp_47216 : IsUnit (small g : O)) (hD : D.CoreArithmeticModelNs)
    (h_step_hyp_23802 : (D.map (residue O)).ArtinGaloisNs2700) :
    ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩) (L : O⸨X⸩), IsCoeffEqZeroPred6 1 Ψ ∧
      CoreArithmeticNs114 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1)) ∧
      L ∈ D.ring ∧ Ψ L = y (2 * g) ∧ ∀ i, value_2 (D.val i) L ∈ maximalIdeal O := by
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  obtain ⟨T, hT, h_step_hyp_19836⟩ := h_step_hyp_23802
  have h_eq_hyp_7178 : (D.toCoreArithmeticNs2430.map (residue O)).CoreArithmeticModelNs :=
    ((hS.val_fld_5560 O g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨Φ₁, ⟨hΦ₁, h_step_hyp_20998⟩, -⟩ := hS.root (ResidueField O) 1 T one_pos (by simp) hT
  have h_step_hyp_11070 : Φ₁ T = single (-1 : ℤ) 1 := by simpa using h_step_hyp_20998
  have h_step_hyp_30194 : IsCoeffEqZeroPred6 1 Φ₁.symm := by
    simpa using (((hS.val_fld_4804 (ResidueField O)).2 1).2 Φ₁ hΦ₁).1
  have h_step_hyp_61742 : ∀ j : ℕ, T ^ j = Φ₁.symm (single (-(j : ℤ)) 1) := by
    intro j
    rw [← core_arithmetic_eq_lem_904, ← h_step_hyp_11070, ← map_pow, AlgEquiv.symm_apply_apply]
  have h_step_hyp_11088 : ∀ j : ℕ, CoreArithmeticEchelonNs2 j (T ^ j) := fun j => by
    rw [h_step_hyp_61742 j]
    exact core_arithmetic_prop_lem_3404 h_step_hyp_30194 (coeff_eq_zero_lem_66 j)
  have h_step_hyp_45458 : ∀ j : ℕ, Φ₁ (T ^ j) = single (-(j : ℤ)) 1 := fun j => by
    rw [h_step_hyp_61742 j, AlgEquiv.apply_symm_apply]
  have h_le_hyp_14778 : ∀ j, 2 * g ≤ j →
      T ^ j = sumDef_436 (D.toCoreArithmeticNs2430.map (residue O)) j (fun l => (T ^ j).coeff (-(l : ℤ))) := by
    intro j hj
    have matrix_linear_eq_lem_5150 := ((hS.val_fld_5560 _ g _ h_eq_hyp_7178).1 (T ^ j)).1 (h_step_hyp_19836 j hj).1
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (j + 1))] at matrix_linear_eq_lem_5150
    · conv_lhs => rw [matrix_linear_eq_lem_5150]
      rw [Finset.sum_range_succ, (h_step_hyp_11088 j).1, one_smul, add_comm]
      rfl
    · intro l hl
      simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
      by_contra hlj
      exact hl (by rw [(h_step_hyp_11088 j).2 _ (by omega), zero_smul])
  let σ := Function.surjInv (residue_surjective (R := O))
  let L : ℕ → O⸨X⸩ := fun j => sumDef_436 D.toCoreArithmeticNs2430 j (fun l => σ ((T ^ j).coeff (-(l : ℤ))))
  have h_step_hyp_14004 : ∀ j, 2 * g ≤ j → (L j).map (residue O) = T ^ j := by
    intro j hj
    rw [core_arithmetic_eq_lem_6104]
    simp only [σ, Function.surjInv_eq]
    exact (h_le_hyp_14778 j hj).symm
  have h_le_hyp_424 : ∀ j, 2 * g ≤ j → CoreArithmeticEchelonNs2 j (L j) := fun j hj => core_arithmetic_prop_lem_1558 hD.1 hj _
  have hunit : IsUnit ((2 * g : ℕ) : O) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) h_step_hyp_47216
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  obtain ⟨Θ, ⟨hΘ, h_eq_hyp_3026⟩, -⟩ := hS.root O (2 * g) (L (2 * g)) (by omega) hunit (h_le_hyp_424 _ le_rfl)
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, h_step_hyp_19010⟩ :=
    (((hS.val_fld_4804 O).2 1).2 Θ hΘ).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_ne_zero_hyp_1552
  have h_step_hyp_22628 : witt_fld = Φ₁ := by
    have h_step_hyp_39322 : IsUnit ((2 * g : ℕ) : ResidueField O) := by
      rw [← map_natCast (residue O)]
      exact hunit.map _
    obtain ⟨Φ₀, -, huniq⟩ := hS.root (ResidueField O) (2 * g) (T ^ (2 * g)) (by omega) h_step_hyp_39322 (h_step_hyp_11088 _)
    have h1 : witt_fld = Φ₀ := huniq witt_fld ⟨h_ne_zero_hyp_1552, by
      rw [← h_step_hyp_14004 _ le_rfl, h_step_hyp_19010, h_eq_hyp_3026, coeff_le_lem]⟩
    have h2 : Φ₁ = Φ₀ := huniq Φ₁ ⟨hΦ₁, by rw [h_step_hyp_45458]⟩
    rw [h1, h2]
  have h_step_hyp_26672 : ∀ j, 2 * g ≤ j → (Θ (L j)).map (residue O) = single (-(j : ℤ)) 1 := by
    intro j hj
    rw [← h_step_hyp_19010, h_step_hyp_14004 j hj, h_step_hyp_22628, h_step_hyp_45458]
  refine ⟨Θ, fun j => Θ (L j), L (2 * g), hΘ, ⟨h_eq_hyp_3026, fun j hj => ⟨Subalgebra.mem_map.2 ⟨L j,
    core_arithmetic_mem_lem_1040 D.toCoreArithmeticNs2430 _ _, rfl⟩, core_arithmetic_prop_lem_3404 hΘ (h_le_hyp_424 j hj.1)⟩⟩, fun j hj n => ?_,
    core_arithmetic_mem_lem_1040 D.toCoreArithmeticNs2430 _ _, rfl, fun i => ?_⟩
  · have hn := congrArg (fun y : (ResidueField O)⸨X⸩ => y.coeff n) (h_step_hyp_26672 j hj.1)
    simp only [HahnSeries.map_coeff] at hn
    show (Θ (L j) - single (-(j : ℤ)) 1).coeff n ∈ maximalIdeal O
    rw [← residue_eq_zero_iff, HahnSeries.coeff_sub, map_sub, hn, ← coeff_le_lem (residue O), HahnSeries.map_coeff,
      sub_self]
  · rw [← residue_eq_zero_iff]
    have core_arithmetic_eq_lem_15176 := ((core_arithmetic_eq_lem_4442 O g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 (ResidueField O) (residue O)
    rw [← core_arithmetic_eq_lem_15176.2, h_step_hyp_14004 _ le_rfl]
    exact (h_step_hyp_19836 (2 * g) le_rfl).2 i

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs1560
