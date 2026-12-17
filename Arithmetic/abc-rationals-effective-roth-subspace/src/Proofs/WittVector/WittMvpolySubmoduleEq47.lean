import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.WittVector.WittMvpolyFinrankLt

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem sum_eq_lem_515 (a : aux_sym_87 dep) :
    aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * aux_sym_3308 p v := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aux_mem_lem_1404 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K 1 0)) 0

private theorem aux_mem_lem_2666 : (1 : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 0 := by
  simpa using aux_mem_lem_1686 (Submodule.zero_mem (submoduleDef_85 p dep K 1 0)) 0

private theorem sum_prod_mem_of_finset_lem_17 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ submoduleDef_45 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1404
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_sym_3570 (aux_mem_lem_1507 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem sum_prod_mem_of_finset_lem_18 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ submoduleDef_85 p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ submoduleDef_85 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2666
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_mem_lem_745 (aux_mem_lem_1686 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem aux_sym_6652 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) :
    Q ∈ submoduleDef_45 p dep K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hγ

private theorem aux_mem_lem_382 {γ : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K 1 γ) :
    Q ∈ submoduleDef_45 p dep K 1 γ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).le

private theorem aux_mem_lem_1478 (I : aux_sym_87 dep) :
    (monomial I 1 : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K 1 (aux_sym_377 p 1 I) :=
  aux_iff_lem_956.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem aux_eq_zero_lem_634 {γ : ℝ} (hγ : γ < 0) {Q : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_85 p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := aux_le_lem_931 (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [aux_iff_lem_956.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (h_step_5712 : ι' → ℕ)

theorem mem_of_coeff_lem_4 (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ submoduleDef_45 p h_step_5712 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) : ev K dep z Q ∈ submoduleDef_45 p h_step_5712 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_sym_6652 ?_ (sum_prod_mem_of_finset_lem_17 a.support _ a (fun v => c * aux_sym_3308 p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * aux_sym_3308 p v) = c * aux_sym_377 p 1 a := by
        rw [sum_eq_lem_515, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hc

theorem mem_of_coeff_lem_5 (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ submoduleDef_85 p h_step_5712 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ∈ submoduleDef_85 p dep K 1 γ) : ev K dep z Q ∈ submoduleDef_85 p h_step_5712 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := sum_prod_mem_of_finset_lem_18 a.support _ a (fun v => c * aux_sym_3308 p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * aux_sym_3308 p v) = c * γ := by
    rw [← aux_iff_lem_956.1 hQ a ha, sum_eq_lem_515, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem sum_lt_of_witt_coeff_lem (Q : AuxStruct4 K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ submoduleDef_85 p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (aux_sym_2679 ε : aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : ι => n))
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (E : aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : κ => n))
    (h_step_54353 : ∀ j, ∀ l < n, (aux_sym_2679 j).coeff l ∈ submoduleDef_45 p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ submoduleDef_85 p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (aux_sym_3628.map (ev K _ r).toRingHom E j)) :
    ev K _ (aux_sym_2679 + ε) Q - ∑ I ∈ (aux_sym_1175 p _ K Q).support with aux_sym_377 p 1 I < 1,
        ev K _ aux_sym_2679 (D p K I Q) * ev K _ ε (monomial I 1) ∈
      aux_sym_8787 p K n k r * submoduleDef_45 p _ K 1 (c * γ) := by
  classical
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_decl_174 aux_sym_2679 ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => aux_sym_377 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := aux_mem_lem_504 I hQ
  by_cases h_step_28546 : aux_sym_377 p 1 I ≤ γ
  · have aux_sym_398 : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [aux_sym_4249.AuxNs4096.aux_sym_9450.aux_eq_lem_8218 (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, aux_eq_lem_16167]
    have h_step_36807 : ev K _ E (monomial I 1) ∈ submoduleDef_85 p (fun _ : κ => n) K 1 (aux_sym_377 p 1 I) := by
      have h := mem_of_coeff_lem_5 (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (aux_mem_lem_1478 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) aux_sym_2679 (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [aux_sym_398]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 h_step_36807 a ha).symm ▸ hI.2
      · exact aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 h_step_36807 a ha).trans_le (h_step_28546.trans hγ)
    · refine aux_sym_6652 ?_ (mem_of_coeff_lem_4 (fun _ : Fin N => n) (fun _ : ι => n) aux_sym_2679 hc h_step_54353
        (aux_mem_lem_382 hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (aux_le_lem_931 (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [aux_eq_zero_lem_634 (sub_neg.2 (not_le.1 h_step_28546)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end aux_sym_4781.AuxNs4098

end
