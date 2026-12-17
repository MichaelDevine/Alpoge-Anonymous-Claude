import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

variable {X Z G : Type}

private lemma aux_eq_lem_6772 (ξ : AuxStruct22 1) : aux_sym_283 (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma continuous_lem_207 : Continuous aux_sym_283 := continuous_pi fun _ => continuous_id

private lemma complex_deriv_lem_134 : Differentiable ℂ aux_sym_283 := differentiable_pi.2 fun _ => differentiable_id

private lemma mvpoly_poly_ne_zero_lem_25 {C : aux_sym_2191 X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (aux_sym_283 t) C.Δ := by
  have aux_sym_398 : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (aux_sym_283 t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), aux_sym_398⟩
  rw [← aux_eq_lem_6772 ξ, ← aux_sym_398, hQ, Polynomial.eval_zero, map_zero]

private lemma of_mvpoly_poly_lem_103 {C : aux_sym_2191 X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (aux_sym_398 : ∀ t, Q.eval t = MvPolynomial.eval (aux_sym_283 t) C.Δ) : (aux_decl_388 C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [aux_decl_388, aux_sym_398]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma aux_lem_30145 {R : aux_sym_2191 X 1} {O : Set (AuxStruct22 1)} {σ : AuxStruct22 1 → X} (h : R.auxDef_2664 O σ) :
    aux_decl_654 R (aux_sym_283 ⁻¹' O) (σ ∘ aux_sym_283) :=
  ⟨h.1.preimage continuous_lem_207, h.2.1.comp continuous_lem_207.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma of_complex_lem_843 {R : aux_sym_2191 X 1} {O : Set ℂ} {τ : ℂ → X} (h : aux_decl_654 R O τ) :
    R.auxDef_2664 ((fun ξ : AuxStruct22 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (aux_eq_lem_6772 ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma norm_sum_le_of_complex_lem_36 {π : Z → X} {Ω : Set X} (h : AuxNs186 G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma norm_sum_eq_of_complex_lem_4 {π : Z → X} {Ω : Set X} (h : AuxNs186 G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : aux_sym_134 π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem aux_lem_13399 : auxDef_12813 := by
  intro aux_sym_8186 frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, aux_sym_4717, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, aux_sym_398⟩ := mvpoly_poly_ne_zero_lem_25 hC.1
  refine ⟨⟨Q, hQ, aux_sym_398⟩, of_mvpoly_poly_lem_103 hQ aux_sym_398, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : AuxStruct22 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [aux_decl_388, aux_eq_lem_6772] using hroots hξ)
    exact ⟨fun i => τ i ∘ aux_sym_283, fun i => aux_lem_30145 (hτ i), fun t ht => hbij (aux_sym_283 t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, h_step_22632⟩ := hcover z hz
    refine ⟨aux_sym_283 ⁻¹' O, σ ∘ aux_sym_283, aux_lem_30145 hσ, ?_, ?_⟩
    · show aux_sym_283 (C.p (π z) 0) ∈ O
      rw [aux_eq_lem_6772]
      exact hO
    · show σ (aux_sym_283 (C.p (π z) 0)) = z
      rw [aux_eq_lem_6772]
      exact h_step_22632
  · intro O τ hτ
    have hσ := of_complex_lem_843 hτ
    obtain ⟨hbase, hg, hloc⟩ := aux_sym_4717 _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => aux_lem_30145 (hg g),
      fun t ht => ⟨hloc (aux_sym_283 t) ht, (aux_sym_8186.aux_sym_8886 1 X C hC).2.2.2.1 _ _ hbase (aux_sym_283 t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (aux_sym_283 t) hσ (of_complex_lem_843 hτ') ht ht' heq
      exact ⟨g, (continuous_lem_207.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨h_step_52819, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp continuous_lem_207.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => norm_sum_eq_of_complex_lem_4 hπ s (hmem t ht)⟩
      · exact (h_step_52819 _ _ (hg g⁻¹)).comp complex_deriv_lem_134.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (norm_sum_le_of_complex_lem_36 hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end aux_sym_5167.aux_sym_7962.Order
