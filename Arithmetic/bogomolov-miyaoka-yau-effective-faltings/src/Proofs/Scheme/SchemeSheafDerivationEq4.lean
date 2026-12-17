module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs4251

open AlgebraicGeometry Module aux_sym_5167.V.aux_sym_956 AuxNs4790

theorem det_eq_of_linear_map_lem {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : AuxNs4790 k}

theorem eq_of_derivation_lem_583 (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    aux_sym_245 u = aux_sym_211 d u • aux_sym_245 y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have h_step_24246 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold aux_sym_245
  rw [det_eq_of_linear_map_lem b, hb, Module.Basis.det_apply, aux_sym_211, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, h_step_24246, Derivation.liftKaehlerDifferential_comp_D]

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs4251

namespace aux_sym_5167.AuxNs416.AuxNs4368

open AlgebraicGeometry Module IsLocalRing CategoryTheory aux_sym_5167.V.aux_sym_956 AuxNs4790 AuxNs4251

theorem aux_lem_2097 : AuxNs4251 := by
  intro hDiv h_step_51528 h_step_28508 h_step_55664 h_step_42902 k _ _ V Y hY
  obtain ⟨D, h_step_26491, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (h_step_51528 k V).2
  have h_step_32150 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := h_step_26491 U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [AuxNs5534] at h
  refine ⟨h_step_32150, fun htop => h_step_32150 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, h_step_4301, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have h_step_36029 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have h_step_41252 : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have h_step_39816 : D.auxDef_9563 U h := fun y hy => h_step_41252 y hy ▸ h_step_26491 U a y hy h_step_36029
  have h_step_11570 : K.auxDef_9563 U (K.eqn x) := fun y hy => hW y (h_step_4301 hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (h_step_11570 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := h_step_28508 k V U ⟨x, hxU⟩
  have hcont : AuxNs711 O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, h_step_29086, hc⟩, -, aux_sym_1515⟩ :=
    h_step_42902 k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω h_step_11570 hnc h_step_39816 hcont
  have hA : h * aux_sym_211 d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at aux_sym_1515
    exact absurd aux_sym_1515 (by simp)
  have h_step_11079 : (h * aux_sym_211 d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ aux_sym_1515
  obtain ⟨⟨aux_sym_8602, h_step_35628⟩, hu0⟩ : (h ≠ 0 ∧ aux_sym_211 d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := eq_of_derivation_lem_583 (h_step_55664 k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, h_step_13428⟩ := id hη
  set F := ∑ e, b e * aux_sym_211 d (z e)
  have h_step_56099 : η = F • aux_sym_245 (t ∘ I) := by
    rw [h_step_13428, show F = ∑ e, b e * aux_sym_211 d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have h_step_22505 : ω = (K.eqn x * c) • aux_sym_245 (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [h_step_22505])
  have h_step_14285 : η = (F / (K.eqn x * c)) • ω := by
    rw [h_step_22505, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), h_step_56099]
  have h_step_24032 : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (h_step_14285 ▸ hη))
  have h_step_42856 : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / aux_sym_211 d u, h, ⟨U, hxU, a, h_step_36029 ▸ Ideal.mem_span_singleton_self a, rfl⟩, aux_sym_8602, ?_, ?_⟩
  · rw [hwe u, smul_smul, h_step_56099]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / aux_sym_211 d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * aux_sym_211 d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem h_step_42856 h_step_24032) h_step_29086) h_step_11079

end aux_sym_5167.AuxNs416.AuxNs4368
