import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_5966 : IsMatrixLinearEqPred744 := by
  intro cl hK k F _ _ _ _ X A B M h_mem_hyp_444 hbase IsPolyCoeffNatDegLePred6 f hf
  have hinf : Infinite k := by
    have := (‹MatrixLinearNs232 k F›).val_fld_5046
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (Place k F) := cl.val_fld_5518 k F
  obtain ⟨P0⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨s, h_step_hyp_40234, hs0, -⟩ := hbase P0
  have hsA := h_mem_hyp_444 h_step_hyp_40234
  have h_finite_hyp_184 : {P : Place k F | P.nat_deg_exists_lem s + A P ≠ 0}.Finite := by
    refine ((cl.val_fld_6160 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (Place k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (matrixDef_200 k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, h_step_hyp_40234⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, h_step_hyp_40234⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', h_step_hyp_41894, h_mvpoly_poly_ne_zero_hyp_22, h_mem_hyp_2656⟩ := hbase P
      have hmem : (⟨s', h_step_hyp_41894⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ matrixDef_200 k (A - Finsupp.single P 1) at hmem
      rw [cl.val_fld_2362] at hmem
      have h1 := (P.matrix_linear_iff_lem_570 h_mvpoly_poly_ne_zero_hyp_22).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (h_finite_hyp_184.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (h_finite_hyp_184.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have matrix_linear_exists_lem_1318 : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := h_mem_hyp_444 t.2
  have h_step_hyp_5336 : ∀ P : Place k F, P.nat_deg_exists_lem s + A P = 0 ∨ P.nat_deg_exists_lem (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.nat_deg_exists_lem s + A P = 0
    · exact Or.inl hP
    right
    have h_le_hyp_2190 : P ∈ h_finite_hyp_184.toFinset := h_finite_hyp_184.mem_toFinset.2 hP
    have hn : (t : F) ∉ matrixDef_200 k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ h_le_hyp_2190)) hmem
    rw [cl.val_fld_2362] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have h_step_hyp_22192 := htA
    rw [cl.val_fld_2362] at h_step_hyp_22192
    have hQP : Q = P := by
      by_contra coeff_ne_zero_of_val_lem
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm coeff_ne_zero_of_val_lem] using h_step_hyp_22192 Q
    subst hQP
    have h1 := (Q.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).1 (h_step_hyp_22192 Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : SchemesCurvesNs8 k F) Q) ≤ Q.nat_deg_exists_lem (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := cl.val_fld_6484 k F A B s t hsA htA hs0 matrix_linear_exists_lem_1318 h_step_hyp_5336 IsPolyCoeffNatDegLePred6 f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul h_step_hyp_40234 hu) (Submodule.mul_mem_mul t.2 core_arithmetic_eq_lem_15176)

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
