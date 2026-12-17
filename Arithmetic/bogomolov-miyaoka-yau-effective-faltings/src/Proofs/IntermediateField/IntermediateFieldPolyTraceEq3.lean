import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open Module AuxNs6291 IntermediateField Polynomial
open scoped NNReal Classical

namespace IntermediateFieldPolyNs6

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_aeval_eq_of_poly_lem_18 (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem aux_le_lem_10229 {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end IntermediateFieldPolyNs6

open IntermediateFieldPolyNs6 in
theorem aux_lem_22513 : auxDef_13661 := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨aux_sym_6778, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := AuxNs699.fld_2218 (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨h_step_20693, h_step_24295⟩ := (hD k K β X.x c).1 ρ hρ aux_sym_6778 inferInstance
  obtain ⟨ν, h_step_2199, h_step_54919⟩ := hT k⟮X.x⟯ K h_step_20693 (φ * aux_sym_310 X b ^ w)
  have h_step_47409 : AuxNs444 β X.x c ρ ν := by
    intro p
    rw [← h_step_24295 p, alg_hom_aeval_eq_of_poly_lem_18, h_step_2199]
  refine ⟨ν, h_step_47409, ?_⟩
  have hpos : ∀ j, 0 < max ρ (aux_decl_53 β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have h_step_5230 : 0 < ∏ j, max ρ (aux_decl_53 β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have h_step_25383 : (ν (aux_sym_310 X b) : ℝ) = ∏ j, max ρ (aux_decl_53 β (c - b j)) := by
    unfold aux_sym_310
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := h_step_47409 (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (aux_sym_377 X), aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * aux_sym_310 X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : aux_sym_3533 (aux_decl_53 β) (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1))) c ρ =
        h_step_20693 (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * aux_sym_310 X b ^ w) ^ (i.1 + 1)))) := by
      rw [← h_step_24295, alg_hom_aeval_eq_of_poly_lem_18]
      unfold traceAevalDef at htrace
      rw [htrace]
    refine aux_le_lem_10229 (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast h_step_54919 (i.1 + 1)
  have hψ : (ν (φ * aux_sym_310 X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (aux_decl_53 β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, h_step_25383]
  unfold aux_sym_7356
  calc _ ≤ (ν (φ * aux_sym_310 X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (aux_decl_53 β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ h_step_5230.ne'), mul_one]

end aux_sym_5167.AuxNs6225.Val
