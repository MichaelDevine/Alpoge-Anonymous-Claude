import Proofs.General.AuxLemmas735
import Proofs.Scheme.SchemeKaehlerIdeal
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleEq5

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs4562 aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5216.IntermediateFieldMvpolyNs66

namespace aux_sym_5167.AuxNs4944

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_mem_lem_1704 (X : AuxNs400 L K) (b : Fin (X.M + 1)) {A : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ}
    (hA : A.IsHomogeneous d) : aeval X.x A / X.x b ^ d ∈ X.aux_sym_7565 b := by
  have h : aeval X.x A / X.x b ^ d = aeval (fun i => X.x i / X.x b) A := by
    simp_rw [div_eq_inv_mul]
    rw [aeval_lem_22 hA, inv_pow]
  rw [h, AuxNs400.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨A, rfl⟩

theorem aux_lem_21336 (X : AuxNs400 L K) (T : Finset K) : ∃ (g : MvPolynomial (Fin (X.M + 1)) L) (d : ℕ),
    g.IsHomogeneous d ∧ aeval X.x g ≠ 0 ∧ ∀ a ∈ T, ∃ A : MvPolynomial (Fin (X.M + 1)) L, A.IsHomogeneous d ∧
      a * aeval X.x g = aeval X.x A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨g, d, hg, hg0, hT⟩ := ih
    have ha : a ∈ IntermediateField.adjoin L (Set.range X.x) := X.intermediate_field_fld_3 ▸ trivial
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L X.x a).1 ha
    by_cases hQ : aeval X.x Q = 0
    · refine ⟨g, d, hg, hg0, fun c hc => (Finset.mem_insert.1 hc).elim (fun h => ?_) (hT c)⟩
      exact ⟨0, isHomogeneous_zero _ _ _, by simp [h, hQ]⟩
    have hP' := (mvpoly_lem_298 P).mul (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) Q.totalDegree)
    have hQ' := (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) P.totalDegree).mul (mvpoly_lem_298 Q)
    refine ⟨_, _, hg.mul hQ', by simp [aeval_eq_of_mvpoly_lem_19 X.x_zero, X.x_zero, hg0, hQ], fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨_, hg.mul hP', ?_⟩
      simp only [map_mul, map_pow, aeval_X, aeval_eq_of_mvpoly_lem_19 X.x_zero, X.x_zero, one_pow, one_mul, mul_one]
      rw [mul_left_comm, div_mul_cancel₀ _ hQ]
    · obtain ⟨A, hA, h⟩ := hT c hc
      exact ⟨_, hA.mul hQ', by rw [map_mul, map_mul _ A, ← h, mul_assoc]⟩

theorem aux_lem_20567 : kaehlerFinsetSumDef := by
  rintro L K _ _ _ _ n T ⟨X₀⟩ hn
  obtain ⟨g, d, hg, hg0, hT⟩ := aux_lem_21336 X₀ T
  obtain ⟨X, hX⟩ := AuxNs376.aux_lem_24282 AuxNs376.aux_lem_6830 AuxNs376.aux_lem_4489 aux_lem_15187
    (AuxNs376.aux_lem_1282 aux_lem_8391) L K X₀ n 1 d (fun _ => g) hn (fun _ => hg) ⟨0, hg0⟩
  refine ⟨X, fun b => (hX b).1, fun b q hq => ?_⟩
  obtain ⟨-, b₀, hb₀, h⟩ := hX b
  obtain ⟨z, e, l, hz, hD, -, hm, -⟩ := h q hq
  refine ⟨z, fun i => (hz i).1, hD, fun O hO hu a ha => ?_⟩
  obtain ⟨A, hA, h_step_43564⟩ := hT a ha
  have hx := X₀.x_ne b₀
  have h_step_18726 : ∏ i, z i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2.1
  have h1 : (∏ i, z i ^ e i)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by simp [map_prod, hu])
  have h2 : a = aeval X₀.x A / X₀.x b₀ ^ d * ((∏ i, z i ^ e i) / (aeval X₀.x g / X₀.x b₀ ^ d)) * (∏ i, z i ^ e i)⁻¹ := by
    rw [← h_step_43564]
    field_simp
  rw [h2]
  exact mul_mem (mul_mem (hO (aux_mem_lem_2205 q (hb₀ (aux_mem_lem_1704 X₀ b₀ hA)))) (hO hm)) h1

theorem aux_lem_24521 : AuxNs1574 := by
  intro K _ _ X n hn hX
  obtain ⟨C, hC⟩ := aux_lem_24245 ℂ K n X hn hX
  exact ⟨C.count, C.fld_1519, C.eqn, C.dim, C.homogeneous, fun y => (hC y).symm, fun y hy =>
    C.smooth y hy.1 ((hC y).2 hy).2⟩

end aux_sym_5167.AuxNs4944
