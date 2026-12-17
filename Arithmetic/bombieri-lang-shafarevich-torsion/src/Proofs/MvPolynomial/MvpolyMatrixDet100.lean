import Proofs.MvPolynomial.MvpolyMatrixDet28

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace AuxNs2556
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem aux_lem_32432 {U : Set (E k)} {F : E k → aux_sym_7951 N} (h : complexCoeffDef_6 U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem continuous_of_complex_analytic_lem_3 {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (aux_decl_36 (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end AuxNs2556

theorem aux_lem_15689 : AuxStruct107 → idealComplexDef_4 → continuousDef_10 → auxDef_1736 → complexDef_468 → auxDef_1927 → complexDef_252 → complexDef_295 := by
  intro _ aux_sym_9551 aux_sym_1372 aux_sym_1403 aux_sym_1168 aux_sym_1009 aux_sym_2765 n N k d a b J _ U G Z ε aux_sym_425 pj aux_sym_3389 Γ hΓ s hs
  subst aux_sym_3389
  obtain ⟨e, γ, ho, aux_sym_741⟩ := aux_sym_425.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → auxDef_2363 a (Z t) Γ' ∧ matrixDetComplexDef_4 a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (aux_sym_9551 n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (aux_sym_741 t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, aux_sym_4919, h_step_54488, aux_sym_6786, Φ, aux_sym_8801, mv⟩ := aux_sym_1372 n N k d a 0 J U G Z ε aux_sym_425 pj s hs
  obtain ⟨μ, mt, aux_sym_3044⟩ := aux_sym_1403 n N k d a 0 J U G Z ε aux_sym_425 pj s O Φ h_step_54488 aux_sym_4919 aux_sym_6786 mv
  have aux_sym_10648 := aux_sym_1009 n a (E k) O Z ⟨s, aux_sym_4919⟩ Φ Γ' aux_sym_8801 (fun t h => (h' t (aux_sym_6786 h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, aux_sym_6866⟩ := mv x s aux_sym_4919
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (aux_sym_6786 t.2)).2 (c t) _ _ (m.aux_sym_5811 t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, aux_sym_4919⟩ _ aux_sym_6866).1
    rw [(m.eq ⟨s, aux_sym_4919⟩ _ aux_sym_6866).1] at ne
    have cd := AuxNs2556.continuous_of_complex_analytic_lem_3 m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := AuxNs2556.aux_lem_32432 (ho l S) (fun t h => (aux_sym_741 t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => aux_sym_6786 (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (aux_decl_36 (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.fld_224, m.aux_sym_5811, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨aux_sym_6866, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (aux_sym_10648.and (h_step_54488.mem_nhds aux_sym_4919))
  have h_step_52094 : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', h_step_52094.trans aux_sym_6786, _, μ, (aux_sym_2765 n _ (E k) O Z Φ μ mt).1 O' h_step_52094 o', fun t h => aux_sym_3044 t (h_step_52094 h), fun t =>
    (aux_sym_1168 n a _ _ _ _ _ (hΓ s hs) (hΓ t (aux_sym_6786 (h_step_52094 t.2)))).2 _ _ (h' s hs).1 (h' t (aux_sym_6786 (h_step_52094 t.2))).1 ((le t t.2).1 _)⟩

end aux_sym_7646.aux_sym_8701
