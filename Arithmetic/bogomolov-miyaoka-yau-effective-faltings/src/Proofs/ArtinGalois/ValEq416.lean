import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

namespace ArtinGaloisNs2532

theorem val_eq_lem_416 {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have coeff_ne_zero_of_val_lem : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)).mp c)

theorem prod_le_of_inj_lem {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (core_arithmetic_eq_lem_4152 : mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (deg_ne_lem X)) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have h_lt_hyp_184 : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg h_lt_hyp_184.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have h_lt_hyp_2154 : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left h_lt_hyp_184
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, max ρ (matrix_linear_le_lem_4 β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [matrix_linear_le_lem_4, sub_self, map_zero, NNReal.coe_zero, max_eq_left h_lt_hyp_184.le, hM]
  have hgs : subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ core_arithmetic_eq_lem_4152
    exact le_ciSup (f := fun π : Fin s × Fin s => subsetLogPrice (matrix_linear_le_lem_4 β) X b w φ (b π.1) (matrix_linear_le_lem_4 β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (deg_ne_lem X) =>
      matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold subsetLogPrice at hgs
  rw [mvpoly_poly_tot_deg_le_lem_206, div_mul_cancel_left₀ h_lt_hyp_184.ne'] at hgs
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have h_step_hyp_38906 : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← h_step_hyp_38906, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) witt_subspace_prop_of_mvpoly_poly_lem_138 _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem prod_mem_lem_156 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (matrix_linear_mem_lem_1702 : IsArtinGaloisEqPred242 X ((φ * derivDef_8 X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have h_ne_zero_hyp_738 : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have h_prod_ne_zero_hyp_8 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * derivDef_8 X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, h_ne_zero_hyp_738, derivDef_8,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at h_prod_ne_zero_hyp_8 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, h_ne_zero_hyp_738, ← matrix_linear_mem_lem_1702,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end ArtinGaloisNs2532

theorem artin_galois_eq_lem_8250 : IsArtinGaloisEqPred1226 := by
  intro _ hPow h_eq_hyp_2228 formHeight h_eq_hyp_8652 k K _ _ _ _ X s b hB β N w V hN h_step_hyp_60142 hV φ hφ core_arithmetic_eq_lem_4152
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (F := K)
  obtain ⟨h_not_hyp_46, hfin, -⟩ := h_eq_hyp_2228 k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => h_not_hyp_46 (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have val_fld_532 : V.valuation (N.factorial : K) = 1 := by
    have core_arithmetic_exists_lem_758 : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at h_step_hyp_60142; exact zero_ne_one h_step_hyp_60142
    rw [← map_natCast (algebraMap k K)]
    refine ArtinGaloisNs2532.val_eq_lem_416 V ((_root_.map_ne_zero _).mpr core_arithmetic_exists_lem_758) ((hV _).mpr h_step_hyp_60142.le) ?_
    rw [← map_inv₀, hV, map_inv₀, h_step_hyp_60142, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN val_fld_532 ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨matrix_linear_mem_lem_1702, IsPolyCoeffNatDegLePred6⟩ := formHeight k K X s b hB w φ hφ (j + 1)
  rw [ArtinGaloisNs2532.prod_mem_lem_156 X b hx w φ i (j + 1) matrix_linear_mem_lem_1702]
  refine h_eq_hyp_8652 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine IsPolyCoeffNatDegLePred6.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact ArtinGaloisNs2532.prod_le_of_inj_lem X b hB.inj β w φ core_arithmetic_eq_lem_4152 i j' hj' ⟨j, hj⟩

end Arithmetic2.Parshin.Val
