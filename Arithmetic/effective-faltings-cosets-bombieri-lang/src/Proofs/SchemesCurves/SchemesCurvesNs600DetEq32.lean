module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.SchemesCurvesNs600

open AlgebraicGeometry Module Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

theorem det_eq_lem_32 {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

theorem schemes_curves_eq_lem_3088 (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    finrankSubmoduleMatrixDef u = matrix_linear_eq_lem_128 d u • finrankSubmoduleMatrixDef y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have h_step_hyp_27416 : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold finrankSubmoduleMatrixDef
  rw [det_eq_lem_32 b, hb, Module.Basis.det_apply, matrix_linear_eq_lem_128, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, h_step_hyp_27416, Derivation.liftKaehlerDifferential_comp_D]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.SchemesCurvesNs600

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554

open AlgebraicGeometry Module IsLocalRing CategoryTheory Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs SchemesCurvesNs600

theorem schemes_curves_eq_lem_226 : SchemesCurvesNs600 := by
  intro hDiv h_step_hyp_58228 h_step_hyp_32340 h_step_hyp_62882 h_step_hyp_48474 k _ _ V Y hY
  obtain ⟨D, h_eq_hyp_4572, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (h_step_hyp_58228 k V).2
  have h_step_hyp_36436 : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := h_eq_hyp_4572 U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [IsUnitAt] at h
  refine ⟨h_step_hyp_36436, fun htop => h_step_hyp_36436 (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, h_eq_hyp_702, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have h_step_hyp_40784 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have h_step_hyp_46676 : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have h_eq_hyp_6942 : D.IsSchemesCurvesMemPred18 U h := fun y hy => h_step_hyp_46676 y hy ▸ h_eq_hyp_4572 U a y hy h_step_hyp_40784
  have h_step_hyp_13122 : K.IsSchemesCurvesMemPred18 U (K.eqn x) := fun y hy => hW y (h_eq_hyp_702 hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (h_step_hyp_13122 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := h_step_hyp_32340 k V U ⟨x, hxU⟩
  have hcont : SchemesCurvesSchemeNs O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, h_mem_hyp_2236, hc⟩, -, zmodDef_48⟩ :=
    h_step_hyp_48474 k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω h_step_hyp_13122 hnc h_eq_hyp_6942 hcont
  have hA : h * matrix_linear_eq_lem_128 d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at zmodDef_48
    exact absurd zmodDef_48 (by simp)
  have h_step_hyp_12548 : (h * matrix_linear_eq_lem_128 d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ zmodDef_48
  obtain ⟨⟨infPlaceFinPlaceDiscrDef, h_lt_hyp_1466⟩, hu0⟩ : (h ≠ 0 ∧ matrix_linear_eq_lem_128 d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := schemes_curves_eq_lem_3088 (h_step_hyp_62882 k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, h_step_hyp_15200⟩ := id hη
  set F := ∑ e, b e * matrix_linear_eq_lem_128 d (z e)
  have h_ne_zero_hyp_2080 : η = F • finrankSubmoduleMatrixDef (t ∘ I) := by
    rw [h_step_hyp_15200, show F = ∑ e, b e * matrix_linear_eq_lem_128 d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have h_step_hyp_25444 : ω = (K.eqn x * c) • finrankSubmoduleMatrixDef (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [h_step_hyp_25444])
  have h_step_hyp_16210 : η = (F / (K.eqn x * c)) • ω := by
    rw [h_step_hyp_25444, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), h_ne_zero_hyp_2080]
  have h_mem_hyp_1904 : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (h_step_hyp_16210 ▸ hη))
  have h_mem_hyp_3294 : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / matrix_linear_eq_lem_128 d u, h, ⟨U, hxU, a, h_step_hyp_40784 ▸ Ideal.mem_span_singleton_self a, rfl⟩, infPlaceFinPlaceDiscrDef, ?_, ?_⟩
  · rw [hwe u, smul_smul, h_ne_zero_hyp_2080]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / matrix_linear_eq_lem_128 d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * matrix_linear_eq_lem_128 d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem h_mem_hyp_3294 h_mem_hyp_1904) h_mem_hyp_2236) h_step_hyp_12548

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
