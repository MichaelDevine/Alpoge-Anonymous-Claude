module
public import Proofs.WittVector.WittMvpolyMatrix45
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHom11
public import Proofs.MvPolynomial.MvpolySubmodulePrimeEq6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_22093 : mvpolyPrimeDef_22 := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA h_step_19626 h_step_31185 aux_sym_6910 _ _ h_step_33150 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, h_step_31429⟩ := aux_lem_26858 p n d t R F A E hF hA h_step_31185
  obtain ⟨h_step_852, h_step_40429⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ aux_sym_377 p optionDef_119 a), monomial a (Q.coeff a) with h_step_14648
  set AuxNs3923 := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ aux_sym_377 p optionDef_119 a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + AuxNs3923 := by
    rw [h_step_14648, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have h_step_16576 : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : aux_sym_87 (fun _ : Option (Fin 3) => n))
      (c : aux_sym_1256.aux_sym_7932 p), P (aux_sym_377 p ω a) →
      ∀ b ∈ (monomial a c : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n)).support, P (aux_sym_377 p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have h_step_10390 : Qh ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E := by
    rw [h_step_14648]
    exact Submodule.sum_mem _ fun a ha =>
      aux_iff_lem_956.2 (h_step_16576 _ (· = E) a _ (aux_iff_lem_956.1 h_step_852 a (Finset.mem_filter.1 ha).1))
  have h_step_51965 : Qh ∈ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_119 1 := by
    rw [h_step_14648]
    exact Submodule.sum_mem _ fun a ha => aux_iff_lem_1923.2 (h_step_16576 _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have h_step_3645 : AuxNs3923 ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      aux_iff_lem_956.2 (h_step_16576 _ (· = E) a _ (aux_iff_lem_956.1 h_step_852 a (Finset.mem_filter.1 ha).1))
  have hlt : AuxNs3923 ∈ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      aux_iff_lem_1923.2 (h_step_16576 _ ((t : ℝ) ≤ ·) a _ (aux_iff_lem_1923.1 h_step_40429 a (Finset.mem_filter.1 ha).1))
  have hlg : AuxNs3923 ∈ submoduleDef_41 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_119 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      aux_iff_lem_1151.2 (h_step_16576 _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have aux_sym_8976 := aux_lem_22258 p n d t R F AuxNs3923 E lam s M τ hd hF aux_sym_6910 h_step_33150 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_3645, hlt⟩, hlg⟩)
  have h_step_30432 := aux_lem_23787 p n d k R F Qh E hd hF h_step_19626 (Submodule.mem_inf.2 ⟨h_step_10390, h_step_51965⟩)
  obtain ⟨h_step_12603, h_step_27671⟩ := Submodule.mem_inf.1 aux_sym_8976
  obtain ⟨aux_sym_2961, aux_sym_7560⟩ := Submodule.mem_inf.1 h_step_12603
  refine ⟨mvpolyAlgHomPrimeDef_2 p n R F AuxNs3923, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨aux_sym_6919.2 fun a ha => (aux_sym_6919.1 aux_sym_2961 a ha).trans h_step_19626, aux_sym_7560⟩, h_step_27671⟩, ?_⟩
  have e : algHomPrimeDef_12 p n R A - mvpolyAlgHomPrimeDef_2 p n R F AuxNs3923 = mvpolyAlgHomPrimeDef_2 p n R F Qh := by
    rw [← h_step_31429, hsplit, map_add]
    ring
  rw [e]
  exact h_step_30432

end aux_sym_5167.AuxNs191
