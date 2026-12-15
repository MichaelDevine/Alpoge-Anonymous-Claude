import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs3756
open Genus
open HahnSeries (single)

theorem core_arithmetic_eq_lem_20822 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    value_2 p (single (-(k : ℤ)) c) = c * p k := by
  unfold value_2
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem core_arithmetic_prop_of_ideal_lem_6 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : SchemesCurvesNs12 O g n}
    (hD : D.CoreArithmeticModelNs) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : IsCoeffEqZeroPred6 1 Ψ)
    (hy : CoreArithmeticNs114 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_step_hyp_56996 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (h_step_hyp_60178 : Ψ L = y (2 * g)) (h_log_supp_eq_hyp : ∀ i, value_2 (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : SchemesCurvesNs12 (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.CoreArithmeticModelNs ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).MatrixLinearNs62 E ν Θ ∧ (∃ z, CoreArithmeticNs114 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          IsCoeffLePred16 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  have h_step_hyp_33954 := core_arithmetic_eq_lem_11594.cells.val_fld_5428
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irred_hyp_68⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_mem_hyp_1878 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irred_hyp_68
  have nat_deg_lt_fld_2 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irred_hyp_68.ne_zero
  set ν : K'ˣ := (Units.mk0 _ nat_deg_lt_fld_2)⁻¹ with hν
  have h_step_hyp_18752 : algebraMap O' K' π * ν = 1 := by simp [hν, nat_deg_lt_fld_2]
  have hL' := hS.val_fld_4804
  obtain ⟨h_step_hyp_19362, h_le_hyp_12496, h_step_hyp_44784⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_le_hyp_12496
  obtain ⟨Θ, hΘ, h_eq_hyp_7168⟩ := ((hL' K').2 ν).1
  have hT : IsCoeffEqZeroPred6 ν (h_step_hyp_19362.trans Θ) := by
    simpa using (((hL' K').2 1).2 h_step_hyp_19362 h_le_hyp_12496).2.1 ν Θ hΘ
  have hX := (hS.val_fld_5560 O g D.toCoreArithmeticNs2430 hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_step_hyp_33954 K' g (D.toCoreArithmeticNs2430.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_eq_hyp_7168, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have matrix_linear_exists_lem_288 : ∀ i, IsWittSubspacePropPred52 (D.toCoreArithmeticNs2430.map σ) (σ ∘ D.val i) ∧
      ∀ x, value_2 (σ ∘ D.val i) (x.map σ) = σ (value_2 (D.val i) x) :=
    fun i => (core_arithmetic_eq_lem_4442 O g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((core_arithmetic_eq_lem_4442 K' g (D.toCoreArithmeticNs2430.map σ) hX.1).2 _ (matrix_linear_exists_lem_288 i).1).2.2.2.2.2 E ν (h_step_hyp_19362.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have h_ne_zero_hyp_30 : ∀ i, value_2 (q i) ((h_step_hyp_19362.trans Θ) (L.map σ)) = σ (value_2 (D.val i) L) := by
    intro i
    rw [← (matrix_linear_exists_lem_288 i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have h_eq_hyp_3026 : (h_step_hyp_19362.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, h_step_hyp_44784, h_step_hyp_60178, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [h_eq_hyp_7168, hm, Units.val_zpow_eq_zpow_val]
    by_cases ideal_iff_lem_88 : m = -((2 * g : ℕ) : ℤ)
    · subst ideal_iff_lem_88
      simp
    · rw [HahnSeries.coeff_single_of_ne ideal_iff_lem_88, HahnSeries.coeff_single_of_ne ideal_iff_lem_88, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, h_step_hyp_19362.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irred_hyp_68.not_isUnit, h_step_hyp_18752,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine core_arithmetic_mem_lem_1086 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_step_hyp_44784]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := h_step_hyp_56996 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_mem_hyp_1878]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have deriv_coeff_nat_deg_le_lem_6 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [deriv_coeff_nat_deg_le_lem_6, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_step_hyp_18752, one_pow, mul_one]
        _ = _ := by ring
  ·
    have core_arithmetic_eq_lem_15176 := h_ne_zero_hyp_30 i
    rw [h_eq_hyp_3026, core_arithmetic_eq_lem_20822] at core_arithmetic_eq_lem_15176
    have h2 : ρ (value_2 (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← h_mem_hyp_1878]
      exact hle (Ideal.mem_map_of_mem ρ (h_log_supp_eq_hyp i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have h_le_hyp_15442 : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (value_2 (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (value_2 (D.val i) L) = algebraMap O' K' (ρ (value_2 (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at core_arithmetic_eq_lem_15176
    have h_eq_hyp_5292 : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left h_step_hyp_18752]
    rw [h_eq_hyp_5292] at core_arithmetic_eq_lem_15176
    have deriv_coeff_nat_deg_le_lem_6 : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [deriv_coeff_nat_deg_le_lem_6] at core_arithmetic_eq_lem_15176
    have coeff_ne_zero_of_val_lem : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    rw [mul_comm (q i (2 * g)), core_arithmetic_eq_lem_15176]
    ring

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs3756
