import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

namespace ArtinGaloisNs2450

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem core_arithmetic_le_lem_5462 (hP : ArtinGaloisStruct524) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).core_arithmetic_le_of_exp_norm_lem p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end ArtinGaloisNs2450

open ArtinGaloisNs2450 in
theorem artin_galois_eq_lem_7358 : IsArtinGaloisEqPred2064 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := MatrixLinearNs232.val_fld_5046 (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have matrix_linear_mem_lem_1702 := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * derivDef_8 X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have h_ne_zero_hyp_1506 : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (core_arithmetic_le_lem_5462 hP β _ c hρ) _
  have zmodDef_48 : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) p c ρ := by
    intro p
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hν p
  have hle : ν ψ ≤ G.toNNReal := by
    refine hS k⟮X.x⟯ K ℝ≥0 ν ψ _ N hN ?_ ?_
    · have h1 := hν (C (N.factorial : k))
      rw [aeval_C, (hP k β c ρ hρ).const, map_natCast] at h1
      have h2 : (β (N.factorial : k) : ℝ) = 1 := by exact_mod_cast hβ
      exact_mod_cast h1.trans h2
    · intro i hi
      rw [← matrix_linear_mem_lem_1702 (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, zmodDef_48, Real.coe_toNNReal _ h_ne_zero_hyp_1506]
      have hg := core_arithmetic_le_lem_5462 hP β (mvpoly_poly_eq_lem_4 X (ψ ^ (i + 1))) c hρ
      have hi' : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (deg_ne_lem X) =>
          matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X (ψ ^ (i + 1))) c ρ
          = (matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have matrixLinearDef_1242 : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have h_lt_hyp_200 : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_eq_hyp_1326 : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ h_ne_zero_hyp_1506] at h2
    rw [hψ, map_mul, map_pow, derivDef_8, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [matrixLinearDef_1242] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ h_lt_hyp_200.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right h_eq_hyp_1326 (pow_nonneg (div_nonneg hρ.le h_lt_hyp_200.le) _)

end Arithmetic2.Parshin.Val
