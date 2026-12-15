import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem supp_sum_mem_lem_34 (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * val_iff_lem_160 p v := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem witt_subspace_mem_of_prime_lem_20 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K 1 0)) 0

private theorem mvpoly_poly_supp_eq_zero_lem_38 : (1 : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 0 := by
  simpa using supp_abs_exists_lem_4 (Submodule.zero_mem (submoduleAbsDef_16 p dep K 1 0)) 0

private theorem sum_prod_mem_lem_72 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ IsSubmoduleAbsLePred p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_of_prime_lem_20
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem sum_prod_mem_lem_74 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ submoduleAbsDef_16 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ submoduleAbsDef_16 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_supp_eq_zero_lem_38
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hγ

private theorem matrix_linear_mem_lem_370 {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K 1 γ :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).le

private theorem supp_eq_zero_lem_12 (I : CombinatoricsGraphNs4 dep) :
    (monomial I 1 : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (deg_ne_lem p 1 I) :=
  supp_iff_lem_32.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem supp_eq_zero_lem_6 {γ : ℝ} (hγ : γ < 0) {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [supp_iff_lem_32.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (h_step_hyp_6540 : ι' → ℕ)

theorem witt_subspace_mem_of_coeff_lem_6 (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) : ev K dep z Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 ?_ (sum_prod_mem_lem_72 a.support _ a (fun v => c * val_iff_lem_160 p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * val_iff_lem_160 p v) = c * deg_ne_lem p 1 a := by
        rw [supp_sum_mem_lem_34, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hQ a ha) hc

theorem witt_subspace_mem_of_coeff_lem_8 (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ submoduleAbsDef_16 p h_step_hyp_6540 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) : ev K dep z Q ∈ submoduleAbsDef_16 p h_step_hyp_6540 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := sum_prod_mem_lem_74 a.support _ a (fun v => c * val_iff_lem_160 p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * val_iff_lem_160 p v) = c * γ := by
    rw [← supp_iff_lem_32.1 hQ a ha, supp_sum_mem_lem_34, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem witt_subspace_prop_of_witt_coeff_lem_14 (Q : CoreArithmeticNs16 K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ submoduleAbsDef_16 p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (MatrixLinearNs766 ε : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : ι => n))
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (E : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : κ => n))
    (h_step_hyp_61424 : ∀ j, ∀ l < n, (MatrixLinearNs766 j).coeff l ∈ IsSubmoduleAbsLePred p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ submoduleAbsDef_16 p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (ArtinGaloisNs1088.map (ev K _ r).toRingHom E j)) :
    ev K _ (MatrixLinearNs766 + ε) Q - ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ K Q).support with deg_ne_lem p 1 I < 1,
        ev K _ MatrixLinearNs766 (D p K I Q) * ev K _ ε (monomial I 1) ∈
      submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 (c * γ) := by
  classical
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.deriv_sum_eq_of_mvpoly_poly_lem_4 MatrixLinearNs766 ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg_ne_lem p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := witt_subspace_mem_lem_86 I hQ
  by_cases h_integrable_hyp_84 : deg_ne_lem p 1 I ≤ γ
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.combinatorics_graph_eq_of_supp_zmod_lem_2 (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, witt_eq_lem_238]
    have h_eq_hyp_6382 : ev K _ E (monomial I 1) ∈ submoduleAbsDef_16 p (fun _ : κ => n) K 1 (deg_ne_lem p 1 I) := by
      have h := witt_subspace_mem_of_coeff_lem_8 (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (supp_eq_zero_lem_12 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) MatrixLinearNs766 (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 h_eq_hyp_6382 a ha).symm ▸ hI.2
      · exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h_eq_hyp_6382 a ha).trans_le (h_integrable_hyp_84.trans hγ)
    · refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => n) (fun _ : ι => n) MatrixLinearNs766 hc h_step_hyp_61424
        (matrix_linear_mem_lem_370 hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (witt_subspace_le_lem_98 (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [supp_eq_zero_lem_6 (sub_neg.2 (not_le.1 h_integrable_hyp_84)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end ExplicitBounds.WittSubspaceNs696

end
