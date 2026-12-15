import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_2030 : IsMatrixLinearEqPred1084 := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, matrix_linear_eq_lem_7804⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, h_mem_hyp_1296, h_ne_zero_hyp_1862, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.val_fld_5518 k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.val_fld_6160 k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.core_arithmetic_iff_lem_16 cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.val_fld_6160 k F _ (hu.ne_zero l)).union
    (cl.val_fld_6160 k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have artin_galois_eq_lem_8148 : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.suppSumProdDef 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.sum_mem_lem_1008 cl.artinGaloisDef_482 _ _ _ fun l _ => ?_
      have h1 : P.suppSumProdDef 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.core_arithmetic_eq_lem_11278 cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.matrix_linear_iff_lem_570 (neg_ne_zero.2 hg0), P.artin_galois_eq_lem_102 cl.val_eq_lem_308, hP.2.2] at this
    omega
  let φ : CoreArithmeticValuesNs2 k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (Place.bij_eq_lem_30 φ)
  have tr : ∀ R f, (τ R).nat_deg_exists_lem (σ f) = R.nat_deg_exists_lem f := fun R f => (cl.val_fld_4910 k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ matrixDef_200 k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (matrix_linear_eq_lem_7804 E).2.1 _ _ (h_mem_hyp_1296 l) _ ((cl.val_fld_2362 k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.matrix_linear_iff_lem_570 (hq.ne_zero l)).1 ((cl.val_fld_2362 k F _ _).1 (h_ne_zero_hyp_1862 l) R)))
  have bound := (matrix_linear_eq_lem_7804 _).2.2.2.2.2.1 _ mem h0 T
  have deg : SchemesCurvesNs8.deg_ne_lem (E'.equivMapDomain τ) = E'.deg_ne_lem := Finsupp.sum_equivMapDomain _ _ _
  rw [witt_subspace_le_lem_1044, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := artin_galois_eq_lem_1044 (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.val_fld_892, cl.val_fld_892, Place.suppSumProdDef, Place.suppSumProdDef, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨matrix_linear_subset_lem_60
      (fun f hf => (hloc _ _ _).2 ((cl.val_fld_2362 k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.val_fld_2362 k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [artin_galois_eq_lem_8148, R.matrix_linear_iff_lem_570 h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
