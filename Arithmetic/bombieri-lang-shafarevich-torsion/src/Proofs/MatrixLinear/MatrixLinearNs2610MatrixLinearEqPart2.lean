import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs2610
end MatrixLinearNs2554.MatrixLinearNs2610
namespace CoreArithmeticNs1970.MatrixLinearNs2610
open MatrixLinearNs2554 MatrixLinearNs2554.MatrixLinearNs2610
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
noncomputable section

theorem matrix_linear_eq_lem_3490 : IsSubmoduleExistsPred104 := fun M κ δ D k G ok => by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ArtinGaloisNs1316 M ArtinGaloisStruct462) {P ∈ D.I | P.totalDegree ≤ k}).1
    (IsNoetherian.noetherian _)
  have l := ok.le
  have t2 := D.two
  choose h d e using fun i => Arithmetic2.PointBounds.core_arithmetic_eq_lem_5504 ArtinGaloisStruct462 (Fin (M + 1)) (Option (Fin (M + 1)) ⊕ s) k
    (Sum.elim (fun o => o.elim (X i - 1) D.F) Subtype.val) (by
      rintro ((_ | j) | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le k.zero_le))
      · exact (D.artin_galois_eq_lem_1890 j).totalDegree_le.trans (by omega)
      · exact (s1 P.2).2) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ArtinGaloisStruct462) (K := AlgebraicClosure ArtinGaloisStruct462)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z (.inl none)
      rw [D.nd x (ok.cut x fun P a b => (Submodule.span_le (p := polyIdealPrimeDef ArtinGaloisStruct462 x)).2 (fun Q c => z (.inr ⟨Q, c⟩))
        (s2.le (Submodule.subset_span ⟨a, b⟩))) (funext fun j => z (.inl (some j)))] at this
      simp at this
  obtain ⟨t, ht⟩ : ∃ t, t = Arithmetic2.PolynomialRingsNs86.matrixLinearDef_144 (Fintype.card (Fin (M + 1))) k := ⟨_, rfl⟩
  rw [← ht] at d
  obtain ⟨L, _, _, _, x, hx⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem D.prime
  refine ⟨t, ?_, fun i j => if x i = 0 then 0 else ∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j))),
    fun i => ?_⟩
  · have a := core_arithmetic_le_lem_5026 (a := M) (x := k) 0
    have b := core_arithmetic_le_lem_3080 0 k
    rw [ht, Fintype.card_fin]
    exact tensorLiouvilleDef_134 5 0 ((((Le.coreArithmeticDef_56 a).add Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14).mul (((Le.coreArithmeticDef_56 b).add Le.abelian_heights_le_lem_14).pow (((Le.coreArithmeticDef_56 a).add Le.abelian_heights_le_lem_14).add Le.abelian_heights_le_lem_14)))
  have hm : ∀ j, (∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j)))).IsHomogeneous t := fun j =>
    IsHomogeneous.sum _ _ _ fun m a => (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 a)).subst
      ((isHomogeneous_X_pow i _).mul (homogeneousComponent_isHomogeneous m _))
  rw [← hx]
  by_cases z : x i = 0
  · simp only [if_pos z, zero_mul, Finset.sum_const_zero, sub_zero]
    exact ⟨Ideal.pow_mem_of_mem _ ((aeval_X x i).trans z) _ (by omega), fun _ => isHomogeneous_zero _ _ _⟩
  simp only [if_neg z]
  refine ⟨?_, hm⟩
  have w : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ z
  have u := congrArg (aeval ((x i)⁻¹ • x)) (e i)
  have v : ∀ P : s, aeval ((x i)⁻¹ • x) P.1 = 0 := fun P => ArtinGaloisNs2846.ideal_eq_zero_lem_14 D.hom hx.ge _ (s1 P.2).1
  have c : ∀ P : ArtinGaloisNs1316 M ArtinGaloisStruct462, P.totalDegree ≤ t → ∑ m ∈ Finset.range (t + 1), aeval ((x i)⁻¹ • x) (homogeneousComponent m P) =
      aeval ((x i)⁻¹ • x) P := fun P b => by
    rw [← map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ b)) fun m _ q => homogeneousComponent_eq_zero _ _
      (not_le.1 (mt Finset.mem_range_succ_iff.2 q)), sum_homogeneousComponent]
  show aeval x _ = 0
  rw [← smul_inv_smul₀ z x, PolynomialRingsNs.matrix_linear_eq_lem_5798 ((isHomogeneous_X_pow i _).sub (IsHomogeneous.sum _ _ _ fun j _ => (hm j).mul (D.artin_galois_eq_lem_1890 j)))]
  refine mul_eq_zero_of_right _ ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_option, map_add, map_sum, map_mul, map_sub, map_one, Sum.elim_inl, Sum.elim_inr,
    Option.elim, aeval_X, w, v, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at u
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, w, one_pow, one_mul, c _ (d _ _), sub_eq_zero]
  exact u.symm

end
end CoreArithmeticNs1970.MatrixLinearNs2610
