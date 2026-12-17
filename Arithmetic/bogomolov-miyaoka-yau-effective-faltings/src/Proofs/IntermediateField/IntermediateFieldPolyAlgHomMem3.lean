import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

namespace AuxNs6544

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : aux_sym_10526 F (c • aux_decl_224 id A) ⊆ aux_sym_10526 F (c' • aux_decl_224 id A) :=
  aux_sym_10526.mono (nsmul_le_nsmul_left (le_of_finset_lem_35 id A) h)

theorem aux_decl_80 {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ aux_sym_10526 F (c • aux_decl_224 id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using aux_sym_10526.aux_decl_224 id ha⟩
  | algebraMap c => exact ⟨0, by simpa using aux_sym_10526.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (submoduleNnrealDef_5 F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (aux_decl_224 id A) c c' ▸ aux_sym_10526.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ aux_sym_10526 F (c • aux_decl_224 id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => aux_decl_80 A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v aux_sym_6589 => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (le_of_finset_lem_35 id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v aux_sym_6589).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end AuxNs6544

open AuxNs6544 in
theorem aux_lem_4052 : auxDef_4497 := by
  intro F M _ _ _ A B hA
  simp only [aux_sym_7037, mem_setOf_eq, aux_sym_10526.aux_lem_17425, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using aux_sym_10526.aux_sym_62⟩
  | insert b B _ ih =>
    obtain ⟨c, f, aux_sym_1305, hf, hB⟩ := ih
    obtain ⟨y, aux_sym_3129, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := aux_decl_80 A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero aux_sym_1305 fun e => aux_sym_3129 (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨aux_sym_10526.mul hf h3, aux_sym_10526.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ aux_sym_10526.mul (hB a ha) h3⟩

end aux_sym_5167.AuxNs727.AuxNs266
