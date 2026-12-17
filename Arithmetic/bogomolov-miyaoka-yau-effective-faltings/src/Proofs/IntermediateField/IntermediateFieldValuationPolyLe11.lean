import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

namespace IntermediateFieldValuationNs54

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem le_of_poly_lem_106 (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ aux_sym_3533 (aux_decl_53 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).aux_sym_6565 p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end IntermediateFieldValuationNs54

open IntermediateFieldValuationNs54 in
theorem aux_lem_23494 : auxDef_13060 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := AuxNs699.fld_2218 (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have aux_sym_6778 := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * aux_sym_310 X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (aux_sym_377 X), aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have h_step_41509 : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (le_of_poly_lem_106 hP β _ c hρ) _
  have aux_sym_1515 : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = aux_sym_3533 (aux_decl_53 β) p c ρ := by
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
      rw [← aux_sym_6778 (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, aux_sym_1515, Real.coe_toNNReal _ h_step_41509]
      have hg := le_of_poly_lem_106 hP β (aux_sym_79 X (ψ ^ (i + 1))) c hρ
      have hi' : aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (aux_sym_377 X) =>
          aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X (ψ ^ (i + 1))) c ρ
          = (aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have aux_sym_8385 : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have h_step_5230 : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_step_7688 : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ h_step_41509] at h2
    rw [hψ, map_mul, map_pow, aux_sym_310, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [aux_sym_8385] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ h_step_5230.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right h_step_7688 (pow_nonneg (div_nonneg hρ.le h_step_5230.le) _)

end aux_sym_5167.AuxNs6225.Val
