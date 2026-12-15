import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

namespace ArtinGaloisNs3004

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : PolynomialRingsNs2238 F (c • core_arithmetic_eq_lem_154 id A) ⊆ PolynomialRingsNs2238 F (c' • core_arithmetic_eq_lem_154 id A) :=
  PolynomialRingsNs2238.mono (nsmul_le_nsmul_left (log_le_lem_442 id A) h)

theorem witt_subspace_eq_of_mvpoly_poly_lem {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ PolynomialRingsNs2238 F (c • core_arithmetic_eq_lem_154 id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using PolynomialRingsNs2238.core_arithmetic_eq_lem_154 id ha⟩
  | algebraMap c => exact ⟨0, by simpa using PolynomialRingsNs2238.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (submoduleDef_134 F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (core_arithmetic_eq_lem_154 id A) c c' ▸ PolynomialRingsNs2238.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ PolynomialRingsNs2238 F (c • core_arithmetic_eq_lem_154 id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => witt_subspace_eq_of_mvpoly_poly_lem A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v core_arithmetic_eq_lem_15176 => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (log_le_lem_442 id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v core_arithmetic_eq_lem_15176).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end ArtinGaloisNs3004

open ArtinGaloisNs3004 in
theorem abs_eq_lem_200 : IsMatrixLinearEqPred560 := by
  intro F M _ _ _ A B hA
  simp only [EffectiveForm, mem_setOf_eq, PolynomialRingsNs2238.polynomial_rings_iff_lem_288, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using PolynomialRingsNs2238.mvpoly_poly_eq_lem⟩
  | insert b B _ ih =>
    obtain ⟨c, f, linear_recurrence_eq_lem_96, hf, hB⟩ := ih
    obtain ⟨y, sumDef_200, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := witt_subspace_eq_of_mvpoly_poly_lem A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero linear_recurrence_eq_lem_96 fun e => sumDef_200 (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨PolynomialRingsNs2238.mul hf h3, PolynomialRingsNs2238.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ PolynomialRingsNs2238.mul (hB a ha) h3⟩

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
