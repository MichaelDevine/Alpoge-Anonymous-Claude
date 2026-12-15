import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.MatrixLinear.ArtinGaloisNs2ValueMod20
import Proofs.MatrixLinear.ArtinGaloisNs2LeSubmodule4
import Proofs.MatrixLinear.ArtinGaloisNs2SpanSubmoduleEq90
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixMatrixDet

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

open MatrixLinearValueNs in
theorem artin_galois_eq_lem_2018 : IsMatrixLinearEqPred368 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.val_fld_1538 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, matrixLinearDef_118 j ρ (a • w) = (j.σ : F →+* F) a • matrixLinearDef_118 j ρ w := fun a w => by ext <;> simp [matrixLinearDef_118]
  have hu : ∀ e, matrixLinearDef_118 j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using matrix_linear_lt_lem_106 (j := j) 1 e
  obtain ⟨μ', prop_fld_496, core_arithmetic_ne_zero_lem_70, -⟩ := o.val_fld_6214 L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (MatrixLinearBaseNs Ω F ρ), ArtinGaloisNs2626 d e → ArtinGaloisNs2626 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) (e.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := matrix_linear_mem_of_mvpoly_poly_lem (j.σ : F →+* F) (fun _ h => h) _ hT (U := polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice (e.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j))) V)
      (fun s hs => Submodule.subset_span (by rw [matrix_linear_eq_lem_11996]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [matrix_linear_lt_lem_106, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨matrix_linear_prop_lem_452 hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', prop_fld_496, matrix_linear_prop_lem_2590 hj hm h2, core_arithmetic_ne_zero_lem_70⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.coreArithmeticDef_826 _ (matrix_linear_prop_lem_2472 h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), matrixLinearDef_118 j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← val_iff_lem_334, hvu, matrix_linear_eq_lem_12692], ?_, (matrix_linear_iff_lem_244 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, matrix_linear_eq_lem_11406]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (valDef_20 j.σ V) heq
      rwa [matrix_linear_eq_lem_3478, matrix_linear_eq_lem_3478, abs_eq_lem_534, abs_eq_lem_534, val_iff_lem_334, ← inj_card_abs_le_lem hj, ← val_eq_lem_206 hj, ← matrix_linear_eq_lem_10968, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (matrix_linear_lt_lem_166 hj) 1 ?_ ?_
        (fun g hg => by rw [abelian_heights_ne_zero_lem_190, ← matrix_linear_eq_lem_11996]; exact Submodule.subset_span hg) (by rw [abelian_heights_ne_zero_lem_190, matrix_linear_eq_lem_11996])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (matrix_linear_iff_lem_244 h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [absSchemeDef, MatrixLinearBaseNs.matrix_linear_eq_lem_120, Prod.map] using matrix_linear_eq_lem_10812 hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.prop_fld_1032
    refine ⟨c, ?_⟩
    rw [abs_eq_lem_4 h]
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have := hc v core_arithmetic_eq_lem_15176
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← matrix_linear_eq_lem_12848 j.τ _ _ hj.κ] at this

theorem matrix_linear_exists_lem_8 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (MatrixLinearBaseNs Ω F ρ)} (h : ConvexMeasureNs1540 E n d) (V : ValuationSubring F) : ∃ i ∈ d, mvpoly_poly_ideal_mem_lem_34 d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem ArtinGaloisNs2626.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (MatrixLinearBaseNs Ω F ρ)} (hf : ArtinGaloisNs2626 d d') (h : ConvexMeasureNs1540 E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ mvpoly_poly_ideal_mem_lem_34 d V) (e : Fin ρ → Ω) :
    s • up F e ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d') V := by
  obtain ⟨i, hi, e1⟩ := matrix_linear_exists_lem_8 h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact artin_galois_mem_of_submodule_lem_14 h0 ((val_le_lem_4 V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open ArtinGaloisNs2.CoreArithmeticNs206 in
theorem artin_galois_subset_lem_60 : IsArtinGaloisEqPred438 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (MatrixLinearBaseNs Ω F ρ), f ⊆ f' → ArtinGaloisNs2626 d f → ArtinGaloisNs2626 e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (matrix_linear_subset_lem_74 hf) (h.le hF.adm hV
      (matrix_linear_eq_lem_7382 hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨matrix_linear_eq_lem_858 hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    abs_eq_lem_4 hs hd ▸ hF.prop_fld_1032⟩, z, μ, 𝒱, matrix_linear_iff_lem_840 hs hd E h2, sum_le_lem_6 hs hd E n o.k.polynomial_rings_mem_of_has_deriv_deriv_lem t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.coreArithmeticDef_826 _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, matrix_linear_eq_lem_7382 hs hd hV],
    by rw [one_mul, abs_le_lem_1964 hs hd hV, heq], abs_eq_lem_4 hs hd ▸ hp, ⟨c, p₀, matrix_linear_mem_lem_1516 hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => abs_eq_lem_4 hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [abelian_heights_ne_zero_lem_190, ← submodule_eq_lem_304 hs hd hV] using Submodule.subset_span hg
  · simp only [abelian_heights_ne_zero_lem_190, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (matrix_linear_subset_lem_74 hs'))
    obtain ⟨i, hi, rfl⟩ := matrix_linear_exists_lem_728 hg
    exact hd' i hi V hV

open ArtinGaloisNs2.CoreArithmeticNs3364 in
theorem artin_galois_ne_zero_lem_468 : IsSchemesCurvesEqPred110 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (MatrixLinearBaseNs Ω F ρ), ArtinGaloisNs2626 d e → ArtinGaloisNs2626 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) (e.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [polynomial_rings_ne_zero_of_matrix_abs_lem, matrix_linear_eq_lem_14056, submodule_iff_lem_154 hc', show (i.matrix_linear_le_lem_2338 c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨matrix_linear_prop_lem_424 hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (matrix_linear_eq_lem_5560 (d := d) b.1 hc).symm ▸ hF.prop_fld_1032⟩, z, μ, 𝒱, matrix_linear_eq_lem_12550 hc h2, matrix_linear_prop_lem_1204 o.k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 o.k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.coreArithmeticDef_826 _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, val_eq_lem_438], ?_,
    (matrix_linear_eq_lem_5560 (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, matrix_linear_eq_lem_7338]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (matrix_linear_eq_lem_5560 (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [coreArithmeticDef_62, matrix_linear_eq_lem_14056])⟩
  · rw [val_eq_lem_272, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [matrix_linear_eq_lem_14056] at hg
    exact Submodule.subset_span (by simpa using hg)

open ArtinGaloisNs2.CoreArithmeticNs194 in
theorem artin_galois_eq_lem_4336 : IsMatrixLinearEqPred1400 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] IsMultiplicativeSpectrumPoint F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (MatrixLinearBaseNs Ω F ρ), (subsetLogPrice (e.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) : Set (IsMultiplicativeSpectrumPoint F ρ)) = T '' subsetLogPrice e := fun e => by
    rw [matrix_linear_eq_of_matrix_lem_1042, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (MatrixLinearBaseNs Ω F ρ), ArtinGaloisNs2626 d e → ArtinGaloisNs2626 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) (e.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (matrixMatrixDetDef m hm).surjective v
    have := convex_measure_mem_lem_322 T (U := polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice (e.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨matrix_linear_prop_of_matrix_det_lem_66 E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    matrix_linear_le_of_matrix_det_lem_28 t E m hm _ d hF.prop_fld_1032⟩, z, μ, 𝒱, matrix_linear_prop_of_matrix_det_lem_10 E m hm _ d z y h2, matrix_linear_prop_of_matrix_lem_256 t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.coreArithmeticDef_826 _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, matrix_linear_eq_of_matrix_lem_350],
    by rw [one_mul, matrix_linear_eq_of_matrix_lem_1288]; exact heq, by rw [matrix_linear_eq_of_matrix_det_lem_146 _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [matrix_linear_eq_of_matrix_lem_486]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (matrix_linear_eq_of_matrix_lem_906 E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [abelian_heights_ne_zero_lem_190]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [abelian_heights_ne_zero_lem_190, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [matrix_linear_eq_of_matrix_det_lem_146 _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
