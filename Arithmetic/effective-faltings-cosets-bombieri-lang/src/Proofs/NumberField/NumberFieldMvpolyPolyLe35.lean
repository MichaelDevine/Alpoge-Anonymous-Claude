module
public import Proofs.NumberField.NumberFieldMod34

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField Module aux_sym_4157 Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem aux_sym_5224 (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ aux_sym_6339 _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, aux_sym_2091]
    exact Nat.cast_nonneg g

private theorem aux_lem_14694 {d : ℕ} (f : AuxNs5658 F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ numberFieldDef_44 g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ aux_sym_5224 (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem exists_of_poly_lem_8 (f : ℤ[X]) : ∃ g, AuxNs4962 g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem aux_lem_31921 : numberFieldDef_91 := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin h_step_54295 ↦ ?_, fun h d f α β hd hα hfin h_step_14909 ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := aux_lem_14694 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_step_54295⟩
  · obtain ⟨g, hF, hf, hβ⟩ := aux_lem_14694 f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_step_14909⟩
  · obtain ⟨g, hg⟩ := exists_of_poly_lem_8 f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end AuxNs3019.AuxNs1893
