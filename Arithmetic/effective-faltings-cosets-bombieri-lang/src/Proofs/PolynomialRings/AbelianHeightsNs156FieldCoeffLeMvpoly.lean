module
public import Proofs.CoreArithmetic.AbelianHeightsNs156CoreArithmeticEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module AbcStatement Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem coeff_le_of_mvpoly_poly_lem_30 (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ log_height_le_lem_88 _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, mvpoly_poly_sum_ne_zero_lem_2]
    exact Nat.cast_nonneg g

private theorem schemes_curves_exists_lem_136 {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ IsPolyLePred g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ coeff_le_of_mvpoly_poly_lem_30 (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem supp_coeff_nat_deg_exists_lem (f : ℤ[X]) : ∃ g, AbelianHeightsFieldNs8 g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem polynomial_rings_eq_lem_7122 : CoreArithmeticStruct198 := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin h_norm_le_hyp_172 ↦ ?_, fun h d f α β hd hα hfin h_ncard_lt_hyp ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := schemes_curves_exists_lem_136 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_norm_le_hyp_172⟩
  · obtain ⟨g, hF, hf, hβ⟩ := schemes_curves_exists_lem_136 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_ncard_lt_hyp⟩
  · obtain ⟨g, hg⟩ := supp_coeff_nat_deg_exists_lem f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end Corollaries.AbelianHeightsNs156
