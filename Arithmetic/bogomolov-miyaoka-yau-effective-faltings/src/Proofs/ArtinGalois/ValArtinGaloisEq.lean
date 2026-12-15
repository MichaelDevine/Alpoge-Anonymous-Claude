import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

namespace ArtinGaloisNs984

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_7848 (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem artin_galois_le_lem_3602 {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end ArtinGaloisNs984

open ArtinGaloisNs984 in
theorem artin_galois_eq_lem_7046 : IsArtinGaloisEqPred2166 := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨matrix_linear_mem_lem_1702, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨h_step_hyp_23374, h_lt_hyp_968⟩ := (hD k K β X.x c).1 ρ hρ matrix_linear_mem_lem_1702 inferInstance
  obtain ⟨ν, h_ne_zero_hyp_74, h_eq_hyp_9616⟩ := hT k⟮X.x⟯ K h_step_hyp_23374 (φ * derivDef_8 X b ^ w)
  have h_step_hyp_53560 : ArtinGaloisNs88 β X.x c ρ ν := by
    intro p
    rw [← h_lt_hyp_968 p, artin_galois_eq_lem_7848, h_ne_zero_hyp_74]
  refine ⟨ν, h_step_hyp_53560, ?_⟩
  have hpos : ∀ j, 0 < max ρ (matrix_linear_le_lem_4 β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_lt_hyp_200 : 0 < ∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have h_step_hyp_28732 : (ν (derivDef_8 X b) : ℝ) = ∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j)) := by
    unfold derivDef_8
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := h_step_hyp_53560 (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * derivDef_8 X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ =
        h_step_hyp_23374 (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1)))) := by
      rw [← h_lt_hyp_968, artin_galois_eq_lem_7848]
      unfold IsArtinGaloisEqPred242 at htrace
      rw [htrace]
    refine artin_galois_le_lem_3602 (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast h_eq_hyp_9616 (i.1 + 1)
  have hψ : (ν (φ * derivDef_8 X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, h_step_hyp_28732]
  unfold subsetLogPrice
  calc _ ≤ (ν (φ * derivDef_8 X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ h_lt_hyp_200.ne'), mul_one]

end Arithmetic2.Parshin.Val
