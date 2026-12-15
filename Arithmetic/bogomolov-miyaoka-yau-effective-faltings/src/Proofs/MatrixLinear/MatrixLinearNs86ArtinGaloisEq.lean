import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem artin_galois_eq_lem_6230 : IsCoreArithmeticEqPred2288 := by
  intro cl co la en IsNormLePred22 k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd coeff_ne_zero_of_val_lem
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.nat_deg_exists_lem (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, mvpoly_poly_val_exists_lem X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (matrix_linear_prop_lem_6 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := IsNormLePred22 k F X f _ _ _ (coeff_ne_zero_of_val_lem.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', matrix_linear_eq_zero_lem_1192, h'⟩ => ?_⟩
  have core_arithmetic_eq_lem_16174 : ∀ P ∈ D ∪ D', MatrixLinearDefsNs X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, matrix_linear_eq_zero_lem_1192 P (by simpa [c] using hP)]
  have injDef_100 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := e1 n e _ r q τ (fun P h => if_pos h) core_arithmetic_eq_lem_16174 injDef_100 h
  obtain ⟨m', h_step_hyp_12540, h_step_hyp_59498⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) core_arithmetic_eq_lem_16174 injDef_100 h'
  have ap : ∀ g, mvpoly_poly_val_exists_lem X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) g = sum_eq_lem_6 X n a' g + (-u) • sum_eq_lem_6 X n a g := fun g => by
    simp only [sum_eq_lem_6, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, coeff_eq_lem_6 X n (if P ∈ D then z P else z' P) P i (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) g) = _ :=
    fun P hP i g => by rw [li, ← core_arithmetic_iff_lem_474 X co (hz P hP), map_add, map_smul, core_arithmetic_iff_lem_474, core_arithmetic_iff_lem_474, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, core_arithmetic_eq_lem_16174, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_step_hyp_12540 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [log_sum_prod_exists_lem, h_step_hyp_59498, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
