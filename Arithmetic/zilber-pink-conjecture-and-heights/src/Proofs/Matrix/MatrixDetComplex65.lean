import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

theorem aux_lem_9021 : auxDef_11691 := by
  intro aux_sym_8118 aux_sym_10307 g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.aux_sym_8474.ne
  have h_step_144 : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : complexDef_360 g → aux_sym_6959 g → ℂ := fun y p => U.x y (C.f p)
  have h_step_45542 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 (α u1) (C.sub h_step_144)) (C.f p)
  obtain ⟨ψ, h_step_7609, hleft, hright⟩ := aux_sym_10307 (aux_sym_6959 g) φ (α u1) h_step_45542 (C.aux_sym_7565 (α u1) h_step_144)
  have h_step_30256 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.aux_sym_8474.maps hu1
  let aux_sym_444 : (d1 ⊕ d2 → ℂ) → aux_sym_6959 g → ℂ := fun w p => R.ξ w (C.f p)
  have h_step_38821 : ∀ w ∈ R.D, AnalyticAt ℂ aux_sym_444 w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.complex_fld w hw) (C.f p)
  have h_step_54439 : ∀ u ∈ R.Δ, aux_sym_444 (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [aux_sym_444, φ, (R.val u hu).2.1]
  have h_step_14476 : AnalyticOnNhd ℂ (fun w => (R.aux_sym_7426 w).det) R.D :=
    ((aux_sym_8118 ℂ _ R.D).2.2 _ R.aux_sym_7426 R.aux_sym_8735).1
  have h_step_25974 : (R.aux_sym_7426 (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, AuxNs4271.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ h_step_144).1)) (C.ne _ h_step_144).2
  let s : (d1 ⊕ d2 → ℂ) → complexDef_360 g := fun w => ψ (aux_sym_444 w)
  have aux_sym_398 : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.aux_sym_7426 w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto aux_sym_444 (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (h_step_38821 _ hw1).continuousAt.tendsto
      rwa [h_step_54439 u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      h_step_7609.eventually_analyticAt.and
        (Filter.Eventually.and (h_step_7609.continuousAt.preimage_mem_nhds
          (by rw [h_step_30256]; exact C.isOpen.mem_nhds h_step_144)) hright)
    filter_upwards [R.aux_sym_8474.fld_1737.mem_nhds hw1, hT.eventually hz,
      (h_step_14476 _ hw1).continuousAt.eventually_ne h_step_25974] with w h_step_37703 hzw hd
    exact ⟨h_step_37703, hzw.1.comp (h_step_38821 w h_step_37703), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  have h_step_24856 : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, h_step_3844, hVo, h_step_699⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.aux_sym_8474.aux_sym_5420.continuousOn.isOpen_inter_preimage R.aux_sym_8474.isOpen isOpen_ball
  have h_step_49070 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.complex_dist_fld_2.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have h_step_9907 : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    aux_sym_7426 := R.aux_sym_7426
    aux_sym_8474 :=
      { fld_1737 := isOpen_ball
        conv := convex_ball _ _
        isOpen := h_step_49070
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, h_step_699⟩
        aux_sym_5420 := R.aux_sym_8474.aux_sym_5420.mono h_step_9907
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.aux_sym_8474.ind u (h_step_9907 hu) }
    sub := h_step_9907.trans R.sub
    aux_sym_8472 := fun u hu => R.aux_sym_8472 u (h_step_9907 hu)
    complex_fld_6 := R.complex_fld_6.mono h_step_24856
    complex_fld := R.complex_fld.mono h_step_24856
    aux_sym_8735 := fun i j => (R.aux_sym_8735 i j).mono h_step_24856
    fld_1247 := fun p => by
      obtain ⟨P, hP0, h_step_49761⟩ := R.fld_1247 p
      exact ⟨P, hP0, fun w hw => h_step_49761 w (h_step_24856 hw)⟩
    aux_sym_2835 := fun w hw => R.aux_sym_2835 w (h_step_24856 hw)
    val := fun u hu => R.val u (h_step_9907 hu)
    s := s
    aux_sym_6307 := fun w hw => (hball w hw).2.1
    aux_sym_1312 := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    aux_sym_5600 := fun u hu => by
      show ψ (aux_sym_444 (a u)) = α u
      rw [h_step_54439 u (h_step_9907 hu)]
      exact h_step_3844 hu.2 }⟩

end aux_sym_6671.aux_sym_298
