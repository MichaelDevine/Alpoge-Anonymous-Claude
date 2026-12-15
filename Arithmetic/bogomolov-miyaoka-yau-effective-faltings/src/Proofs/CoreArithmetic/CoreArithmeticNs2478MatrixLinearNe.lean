import Proofs.CoreArithmetic.CoreArithmeticNs2478SumMem1812

noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2478
open CoreArithmeticNs3662 ArtinGaloisNs1674
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (L : LinearRecurrenceNs64)

omit [MatrixLinearNs232 k K] in
theorem matrix_linear_ne_lem_82 (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [MatrixLinearNs232 k K] in
theorem polynomial_rings_ne_zero_lem_8 (X : Frame k K) : X.x ≠ 0 := by
  have := matrix_linear_ne_lem_82 X 0
  rwa [map_zero] at this

include L

theorem core_arithmetic_exists_lem_210 (X : Frame k K) (P : Place k K) : ∃ (z : K) (CombinatoricsGraphNs140 : Derivation k K K),
    P.nat_deg_exists_lem z = 1 ∧ CombinatoricsGraphNs140 z = 1 ∧ (∀ f, X.D f = X.D z * CombinatoricsGraphNs140 f) ∧ X.K P = -P.nat_deg_exists_lem (X.D z) := by
  obtain ⟨z, hz⟩ := L.val_fld_3306 k K P
  obtain ⟨CombinatoricsGraphNs140, hDz⟩ := L.val_fld_2444 k K z (core_arithmetic_ne_lem_166 L hz)
  refine ⟨z, CombinatoricsGraphNs140, hz, hDz, fun f => ?_, L.val_fld_2682 k K X P z hz⟩
  have h := L.val_fld_2134 k K CombinatoricsGraphNs140 X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem artin_galois_eq_zero_lem_10 (P : Place k K) : P.nat_deg_exists_lem (1 : K) = 0 := by
  have := L.val_fld_270 k K P 1 one_ne_zero
  rwa [map_one] at this

theorem core_arithmetic_le_lem_5372 (X : Frame k K) (P : Place k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.nat_deg_exists_lem X.x) ∧ (X.K P < 0 → P.nat_deg_exists_lem X.x < 0) := by
  obtain ⟨z, CombinatoricsGraphNs140, hz, hDz, h_nat_deg_hyp_6, hK⟩ := core_arithmetic_exists_lem_210 L X P
  have h1 : X.D z * CombinatoricsGraphNs140 X.x = 1 := by rw [← h_nat_deg_hyp_6]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : CombinatoricsGraphNs140 X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.val_eq_lem_308 k K P _ _ ha hb
  rw [h1, artin_galois_eq_zero_lem_10 L] at h2
  have hx := polynomial_rings_ne_zero_lem_8 X
  by_cases h0 : 0 ≤ P.nat_deg_exists_lem X.x
  · have h3 := artin_galois_mem_lem_154 L hz CombinatoricsGraphNs140 hDz (Or.inr h0 : P.suppSumProdDef 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := core_arithmetic_prop_lem_628 L hz CombinatoricsGraphNs140 hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem norm_exists_lem_128 (X : Frame k K) (P : Place k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.nat_deg_exists_lem (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.nat_deg_exists_lem f) := by
  obtain ⟨z, CombinatoricsGraphNs140, hz, hDz, h_nat_deg_hyp_6, hK⟩ := core_arithmetic_exists_lem_210 L X P
  rw [h_nat_deg_hyp_6] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : CombinatoricsGraphNs140 f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.val_eq_lem_308 k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.nat_deg_exists_lem f
  · have h3 := artin_galois_mem_lem_154 L hz CombinatoricsGraphNs140 hDz (Or.inr h0 : P.suppSumProdDef 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := core_arithmetic_prop_lem_628 L hz CombinatoricsGraphNs140 hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end Arithmetic2.EffectiveForm.CoreArithmeticNs2478
