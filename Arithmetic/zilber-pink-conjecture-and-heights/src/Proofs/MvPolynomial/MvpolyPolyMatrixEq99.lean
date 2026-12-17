import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

private lemma eq_of_complex_continuous_lem_5 {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : AuxNs1017 D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, aux_sym_398⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v aux_sym_6589
    have := aux_sym_398 v aux_sym_6589
    rw [aux_sym_7206, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem aux_lem_12778 : auxDef_12466 := by
  intro n1 aux_sym_3207 aux_sym_2544 aux_sym_8021 g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, h_step_56181⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, h_step_25060⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have h_step_30090 : AnalyticOnNhd ℂ α D := h_step_56181.mono (ball_subset_ball (min_le_left _ _))
  have h_step_15989 : Set.MapsTo α D C.W := fun u hu => h_step_25060 (ball_subset_ball (min_le_right _ _) hu)
  have h_step_43265 : IsOpen D := isOpen_ball
  have h_step_33002 : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have h_step_56053 : (0 : ℂ) ∈ D := mem_ball_self hρ
  have h_step_31870 : D.Nonempty := ⟨0, h_step_56053⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.aux_sym_5420.mono C.sub)) j
  have h_step_3941 : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 h_step_30090 p
  have h_step_2897 : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp h_step_30090 h_step_15989
  let F : ℂ → aux_sym_6959 g ⊕ aux_sym_6959 g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact h_step_3941 p
    · exact h_step_2897 (C.f p)
  let aux_sym_7260 : ℂ → aux_sym_8611 g × aux_sym_8611 g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => aux_sym_7260 u e) D := by
    intro e u hu
    have hW := h_step_15989 hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.complex_fld_19 _ hW).comp (h_step_30090 u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.aux_sym_5986 (α u) e.1 e.2) u :=
      (C.complex_fld_14 e.1 e.2 _ (C.sub hW)).comp (h_step_30090 u hu)
    have h_step_55675 : (fun u => aux_sym_7260 u e) = fun u => (C.μ (α u))⁻¹ * C.aux_sym_5986 (α u) e.1 e.2 := by
      funext u
      simp [aux_sym_7260, AuxNs4271.G]
    rw [h_step_55675]
    exact hμ.mul hG
  obtain ⟨s, h_step_30776, h_step_22872⟩ := (aux_sym_8021 ℂ (aux_sym_6959 g ⊕ aux_sym_6959 g) D F).1 h_step_31870
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have aux_sym_8036 : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [h_step_43265.mem_nhds h_step_56053] with u hu
      funext p
      exact eq_of_complex_continuous_lem_5 h_step_33002 (h_step_3941 p).continuousOn (h_step_22872 (.inl p)) hu h_step_56053
    · exact h.to_subtype
  obtain ⟨t, h_step_52496, h_step_55173⟩ := (aux_sym_8021 ℂ (aux_sym_8611 g × aux_sym_8611 g) D aux_sym_7260).2 s (fun u (i : s) => F u i.1) h_step_30776
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => aux_sym_7260 u i.1),
    ⟨hρ, h_step_30090, h_step_15989, ?_, h_step_52496, aux_sym_8036, fun p => h_step_22872 (.inl p), ?_, fun i j => h_step_55173 (i, j)⟩,
    (n1 s).2 D _ h_step_33002 hFs h_step_30776 0 h_step_56053⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, h_step_12408⟩, hR⟩ :=
      aux_sym_3207 (aux_sym_6959 g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.aux_sym_7565 (hxW j).continuousOn (C.aux_sym_9447 j)
        (Set.image_subset_iff.2 h_step_15989) (h_step_31870.image α)
    exact aux_sym_2544 ℂ s (aux_sym_6959 g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R h_step_43265 h_step_33002 (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), h_step_22872 (.inr k)⟩) ⟨u0, hu0, h_step_12408⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end aux_sym_6671.aux_sym_298
