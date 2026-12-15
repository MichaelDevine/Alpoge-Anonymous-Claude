module
public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : SchemesCurvesNs262 g n n' ι B S R K}

namespace SchemesCurvesNs262.MatrixLinearNs1306

variable (μ : 𝒟.MatrixLinearNs1306 J L) (y : R →+* A)

private theorem matrix_linear_eq_lem_5330 (ω ω' : 𝒟.forms) :
    μ.mvpolyPolyCoeffDef y (ω + ω') = μ.mvpolyPolyCoeffDef y ω + μ.mvpolyPolyCoeffDef y ω' := by
  ext l; simp [mvpolyPolyCoeffDef]

private theorem polynomial_rings_eq_lem_5208 (t : R) (ω : 𝒟.forms) : μ.mvpolyPolyCoeffDef y (t • ω) = y t • μ.mvpolyPolyCoeffDef y ω := by
  ext l; simp [mvpolyPolyCoeffDef]

private theorem sum_mem_lem_840 {κ : Type} (s : Finset κ) (ω : κ → 𝒟.forms) :
    μ.mvpolyPolyCoeffDef y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.mvpolyPolyCoeffDef y (ω i) := by
  ext l; simp [mvpolyPolyCoeffDef]

end SchemesCurvesNs262.MatrixLinearNs1306

private theorem matrix_linear_prop_of_prime_lem_30 [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_step_hyp_46816 : IsPrimeEqZeroPred2) (hT : IsMatrixLinearExistsPred6) {f' : σ → B} {W' : B}
    (F' : SchemesCurvesNs160 ℤ f' W') {δ : B → R} {h_step_hyp_14386 : Fin g → 𝒟.forms} {h_step_hyp_49572 : σ → Fin g → 𝒟.forms}
    (hδ : CoreArithmeticNs1076 p 𝒟.base 1 δ) (hF' : 𝒟.IsSchemesCurvesPropPred106 p F' δ h_step_hyp_14386 h_step_hyp_49572) {ε : R} {j : B → R}
    {h_step_hyp_28918 : Fin g → 𝒟.forms} (hj : CoreArithmeticNs1076 p 𝒟.base ε j) (h_step_hyp_53338 : 𝒟.SchemesCurvesNs68 p ε j h_step_hyp_28918) (a : Fin g) :
    ∃ z : 𝒟.submoduleDef_2 n, 𝒟.base W' ^ p • h_step_hyp_28918 a =
      ε • h_step_hyp_14386 a + ∑ s, j (f' s) • h_step_hyp_49572 s a + 𝒟.schemesCurvesDef_20 z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_exists_hyp_268⟩ := h_step_hyp_46816 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.core_arithmetic_eq_lem_114 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.sumDef_594 p 𝒟.base δ) (F'.schemesCurvesDef_286 p 𝒟.base))
    (Option.elim · h_step_hyp_14386 h_step_hyp_49572) ε j h_step_hyp_28918 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_step_hyp_53338.core_arithmetic_eq_lem_114
    (by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option] using
        h_exists_hyp_268 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [SchemesCurvesNs262.SchemesCurvesNs576.matrix_eq_lem_2396] at hz
  simpa [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem abs_eq_lem_1358 : IsMatrixLinearEqPred1116 := by
  intro h_step_hyp_46816 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    h_step_hyp_18264 h_step_hyp_14386 ϖ h_step_hyp_49572 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, core_arithmetic_le_lem_6836, -, -, h_exists_hyp_268⟩ := h_step_hyp_46816 p B R σ f W F 𝒟.base δ hδ
  have hd := h_exists_hyp_268 A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.mvpolyPolyMatrixDef_126 y β γ (fun a => t • v a) = t ^ g * μ.mvpolyPolyMatrixDef_126 y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [SchemesCurvesNs262.MatrixLinearNs1306.mvpoly_poly_sum_eq_lem_22, SchemesCurvesNs262.MatrixLinearNs1306.mvpoly_poly_sum_eq_lem_22, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := matrix_linear_prop_of_prime_lem_30 h_step_hyp_46816 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => matrix_linear_prop_of_prime_lem_30 h_step_hyp_46816 hT F' hδ hF' (core_arithmetic_le_lem_6836 i) (hF.2 i) a
  have hv₀ := congrArg (μ.mvpolyPolyCoeffDef y) hz₀
  have core_arithmetic_eq_lem_15176 := fun i => congrArg (μ.mvpolyPolyCoeffDef y) (hz i)
  simp only [SchemesCurvesNs262.MatrixLinearNs1306.matrix_linear_eq_lem_5330, SchemesCurvesNs262.MatrixLinearNs1306.polynomial_rings_eq_lem_5208, SchemesCurvesNs262.MatrixLinearNs1306.sum_mem_lem_840,
    map_pow, zero_smul, zero_add] at hv₀ core_arithmetic_eq_lem_15176
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.mvpolyPolyCoeffDef y (h_step_hyp_49572 s a) =
      ∑ s, y (F.sumDef_594 p 𝒟.base δ (f' s)) • μ.mvpolyPolyCoeffDef y (h_step_hyp_49572 s a) +
        ∑ i, η (f i) • ∑ s, y (F.schemesCurvesDef_286 p 𝒟.base i (f' s)) • μ.mvpolyPolyCoeffDef y (h_step_hyp_49572 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.mvpolyPolyCoeffDef y (h_step_hyp_18264 a) + ∑ s, η (f s) • μ.mvpolyPolyCoeffDef y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.mvpolyPolyCoeffDef y (h_step_hyp_14386 a) + ∑ s, η (f' s) • μ.mvpolyPolyCoeffDef y (h_step_hyp_49572 s a)) =
      μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 z₀) + ∑ i, η (f i) • μ.mvpolyPolyCoeffDef y (𝒟.schemesCurvesDef_20 (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), core_arithmetic_eq_lem_15176, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end Arithmetic2.AbelianHeights.MatrixLinearNs24
