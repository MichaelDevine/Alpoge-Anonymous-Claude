module
public import Proofs.MvPolynomial.MvpolyCoeffSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5613
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem mvpoly_aeval_ne_zero_lem_2 (P : Pair) (y : P.K) :
    ∃ a b : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x b ≠ 0 ∧ aeval P.x b * y = aeval P.x a := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.intermediate_field_fld_3]; exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, C (r.den : ℤ), by simp, ?_⟩
    simp only [eq_intCast, eq_ratCast, map_intCast, map_natCast]
    rw [Rat.cast_def]
    field_simp
  | add z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * d + c * b, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_add, map_mul]
    rw [← he, ← hf]
    ring
  | inv z _ hz =>
    obtain ⟨a, b, hb, he⟩ := hz
    by_cases h0 : z = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← he]; exact mul_ne_zero hb h0
      · rw [← he]; field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * c, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_mul]
    rw [← he, ← hf]
    ring

theorem aux_exists_lem_41 (P : Pair) (y : P.K) : ∃ g, AuxNs6360 g P.x y := by
  obtain ⟨a, b, hb, he⟩ := mvpoly_aeval_ne_zero_lem_2 P y
  obtain ⟨ga, ha⟩ := aux_lem_13398 a
  obtain ⟨gb, hb'⟩ := aux_lem_13398 b
  exact ⟨max ga gb, a, b, aux_sym_6714 (le_max_left _ _) ha,
    aux_sym_6714 (le_max_right _ _) hb', hb, he⟩

theorem aux_exists_lem_256 (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K) :
    ∃ g, ∀ i, AuxNs6360 g P.x (y i) := by
  have := Fintype.ofFinite ι
  choose g hg using fun i => aux_exists_lem_41 P (y i)
  exact ⟨∑ i, g i, fun i =>
    aux_sym_3880 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hg i)⟩

end aux_sym_5167.AuxNs890.AuxNs5613
