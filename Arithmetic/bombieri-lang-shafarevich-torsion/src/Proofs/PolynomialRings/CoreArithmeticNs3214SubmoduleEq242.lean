import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology Metric Matrix
open scoped ComplexOrder
open SmoothHypersurfaces

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs1896
variable {n N d : ℕ} {J : Type} {G : J → MatrixLinearNs2040 N}

theorem submodule_eq_lem_242 {P : MatrixLinearNs2040 N} (h : P.IsHomogeneous d) (a : ℂ) (y : E N) : eval (a • y) P = a ^ d * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i ∈ m.support, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem polynomial_rings_eq_lem_5762 {a : ℂ} (h : a ≠ 0) (x : E N) : matrix_linear_iff_of_submodule_lem_24 (a • x) = matrix_linear_iff_of_submodule_lem_24 x := by
  ext i j
  have : tensorLiouvilleDef_126 (a • x) (a • x) = a * star a * tensorLiouvilleDef_126 x x := by
    simp only [tensorLiouvilleDef_126, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [matrix_linear_iff_of_submodule_lem_24, matrix_linear_iff_of_submodule_lem_24, of_apply, of_apply, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', mul_mul_mul_comm, mul_div_mul_left _ _ (mul_ne_zero h (star_ne_zero.2 h))]
theorem matrix_linear_exists_lem_198 (h : ∀ j, (G j).IsHomogeneous d) : IsCompact (matrix_linear_iff_of_submodule_lem_24 '' cone_2 G) := by
  have nz : ∀ x ∈ sphere (0 : E N) 1, x ≠ 0 := fun x m => ne_of_mem_sphere m one_ne_zero
  have e : matrix_linear_iff_of_submodule_lem_24 '' cone_2 G = matrix_linear_iff_of_submodule_lem_24 '' (sphere 0 1 ∩ ⋂ j, {x | eval x (G j) = 0}) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun x m => ⟨nz x m.1, fun j => Set.mem_iInter.1 m.2 j⟩)
    rintro _ ⟨x, m, rfl⟩
    have a : ((‖x‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 m.1))
    exact ⟨_, ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℂ) m.1), Set.mem_iInter.2 fun j => (submodule_eq_lem_242 (h j) _ x).trans (mul_eq_zero_of_right _ (m.2 j))⟩, polynomial_rings_eq_lem_5762 a x⟩
  rw [e]
  refine ((isCompact_sphere 0 1).inter_right (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)).image_of_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ContinuousOn.div (f := fun x : E N => x i * star (x j)) (g := fun x => tensorLiouvilleDef_126 x x) (by fun_prop)
      (continuous_id.star.dotProduct continuous_id).continuousOn fun x m z => nz x m.1 (dotProduct_star_self_eq_zero.1 z))

variable {M : Type} [TopologicalSpace M] {ε : M → CoreArithmeticNs1920 N}
theorem sum_ne_zero_of_abs_lem {c c₀ : ComplexAnalyticNs64 n M} {x : M} (m : x ∈ c.source ∩ c₀.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c₀.source :=
  (c.open_target.eventually_mem (c.map_source m.1)).and ((c.tendsto_symm m.1).eventually (c₀.open_source.mem_nhds m.2))
theorem polynomial_rings_prop_of_diff_lem (matrix_linear_eq_lem_6810 : IsTensorLiouvilleEqPred4) {c c₀ : ComplexAnalyticNs64 n M} {p : E n → E N} (hp : ∀ x ∈ c₀.source, ConvexMeasureNs1122 G ε c₀ p x)
    (h : ∀ x ∈ c.source ∩ c₀.source, DifferentiableAt ℂ (c₀ ∘ c.symm) (c x) ∧ DifferentiableAt ℂ (c ∘ c₀.symm) (c₀ x)) {x : M} (m : x ∈ c.source ∩ c₀.source) :
    IsTensorLiouvilleEventuallyPred4 ε c (p ∘ c₀ ∘ c.symm) x := by
  refine ⟨m.1, (sum_ne_zero_of_abs_lem m).mono fun y ⟨t, s⟩ => ?_⟩
  have norm_sum_eq_lem_28 := sum_ne_zero_of_abs_lem (c := c) ⟨c.map_target t, s⟩
  rw [c.right_inv t] at norm_sum_eq_lem_28
  have a : AnalyticAt ℂ (c₀ ∘ c.symm) y := matrix_linear_eq_lem_6810 n _ _ y (norm_sum_eq_lem_28.mono fun z ⟨t, s⟩ => c.right_inv t ▸ (h _ ⟨c.map_target t, s⟩).1)
  obtain ⟨⟨i₁, i₂⟩, -, e, -⟩ := (hp _ s).2.self_of_nhds
  refine ⟨⟨AnalyticAt.comp (f := c₀ ∘ c.symm) i₁ a, fun b w z => ?_⟩, e.trans (congrArg ε (c₀.left_inv s))⟩
  rw [fderiv_comp y (f := c₀ ∘ c.symm) i₁.differentiableAt a.differentiableAt] at z
  refine (i₂ b (fderiv ℂ (c₀ ∘ c.symm) y w) z).imp_right fun z => ?_
  have : (c ∘ c₀.symm) ∘ c₀ ∘ c.symm =ᶠ[𝓝 y] id := norm_sum_eq_lem_28.mono fun z ⟨t, s⟩ => (congrArg c (c₀.left_inv s)).trans (c.right_inv t)
  have := DFunLike.congr_fun ((fderiv_comp y (f := c₀ ∘ c.symm) (h _ ⟨c.map_target t, s⟩).2 a.differentiableAt).symm.trans (this.fderiv_eq.trans fderiv_id)) w
  rw [ContinuousLinearMap.comp_apply, z, map_zero] at this
  exact this.symm

variable [ChartedSpace (E n) M] (pt : IsTensorLiouvilleEventuallyPred8) {p : M → E n → E N} (hp : ∀ x₀, ∀ x ∈ (chartAt (E n) x₀).source, ConvexMeasureNs1122 G ε (chartAt (E n) x₀) (p x₀) x)
include pt hp
theorem artin_galois_prop_lem_1672 (matrix_linear_eq_lem_6810 : IsTensorLiouvilleEqPred4) (h : ∀ j, (G j).IsHomogeneous d) (c : ComplexAnalyticNs64 n M) : IsDiffMemPred c ↔ ∀ x ∈ c.source, ∃ q, ConvexMeasureNs1122 G ε c q x := by
  have z {c : ComplexAnalyticNs64 n M} {q : E n → E N} {x : M} (h : ConvexMeasureNs1122 G ε c q x) : IsTensorLiouvilleEventuallyPred4 ε c q x := ((pt n N d J M G ε c c q q x).1 h).1
  refine ⟨fun H x m => ?_, fun H x₀ x m => ?_⟩
  · have s := hp x x (mem_chart_source _ x)
    exact ⟨_, ((pt n N d J M G ε c _ _ _ x).2 (polynomial_rings_prop_of_diff_lem matrix_linear_eq_lem_6810 (hp x) (H x) ⟨m, s.1⟩) (z s)).1 h s⟩
  · obtain ⟨q, hq⟩ := H x m.1
    exact ⟨((pt n N d J M G ε _ _ _ _ x).2 (z hq) (z (hp x₀ x m.2))).2.1.differentiableAt, ((pt n N d J M G ε _ _ _ _ x).2 (z (hp x₀ x m.2)) (z hq)).2.1.differentiableAt⟩
theorem schemes_curves_exists_lem_122 (fl : IsDerivSumIffPred2) {c : ComplexAnalyticNs64 n M} {q : E n → E N} {x : M} (h : ConvexMeasureNs1122 G ε c q x) : convexMeasureDef_610 (fun x => norm_ne_zero_of_deriv_inj_lem (p x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] norm_ne_zero_of_deriv_inj_lem q := by
  filter_upwards [((pt n N 0 J M G ε c c q q x).1 h).2, h.2, c.open_target.mem_nhds (c.map_source h.1)] with y a b t
  have s := hp _ _ (mem_chart_source _ (c.symm y))
  obtain ⟨-, τ, r, ar, e⟩ := (pt n N 0 J M G ε _ _ _ _ _).2 ((pt n N 0 J M G ε c c q q _).1 a).1 ((pt n N 0 J M G ε _ c _ q _).1 s).1
  rw [c.right_inv t] at τ ar e
  exact ((fl n N q q y b.1).2.2.2.2.2.2.2 (p (c.symm y)) q (chartAt (E n) (c.symm y) ∘ c.symm) r 0 s.2.self_of_nhds.1 τ ar (e.mono fun _ => And.right)).1.symm
end PolynomialRingsNs1896

open PolynomialRingsNs1896 in
theorem polynomial_rings_eq_lem_1036 : IsTensorLiouvilleEqPred4 → IsDerivSumIffPred2 → IsTensorLiouvilleEventuallyPred8 → IsTensorLiouvilleExistsPred14 → IsContExistsPred24 → IsTensorLiouvilleExistsPred68 := by
  intro matrix_linear_eq_lem_6810 fl pt ge gc n N k d a b J _ U G F s hs
  have ln : IsTensorLiouvilleEqPred68 (G s) (Subtype.val : matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s) → CoreArithmeticNs1920 N) := ⟨IsEmbedding.subtypeVal, Subtype.range_coe⟩
  have ex (x : matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s)) : ∃ (c : ComplexAnalyticNs64 n (matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s))) (p : E n → E N), x ∈ c.source ∧ ∀ x' ∈ c.source, ConvexMeasureNs1122 (G s) Subtype.val c p x' := by
    obtain ⟨z, m, e⟩ := x.2
    obtain ⟨Ω, D, O, l, L, P, matrixLinearDef_1292, h_eq_hyp_9182, schemesCurvesDef_228, -, mvpolyPolyDef_976⟩ := ge n N k d a b J U G F s hs z m
    obtain ⟨deriv_norm_eq_zero_of_supp_lem, CoreArithmeticNs2170⟩ := matrixLinearDef_1292.combinatorics_graph_eq_lem_462 s schemesCurvesDef_228 z ⟨m, h_eq_hyp_9182⟩ mvpolyPolyDef_976
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G Ω D O l L P matrixLinearDef_1292 ⟨_, deriv_norm_eq_zero_of_supp_lem⟩
    obtain ⟨c, t, -, h⟩ := h s schemesCurvesDef_228 (F.form s hs) _ _ ln
    have t' : L z ∈ c.target := t.ge deriv_norm_eq_zero_of_supp_lem
    have : c.symm (L z) = x := Subtype.ext ((h _ (c.map_target t')).2.1.trans (by rw [c.right_inv t', CoreArithmeticNs2170, e]))
    exact ⟨c, _, this ▸ c.map_target t', fun x' m' => (h x' m').2.2⟩
  choose c p hc hp using ex
  let _ : ChartedSpace (E n) (matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s)) := ⟨Set.range c, c, hc, Set.mem_range_self⟩
  have := isCompact_iff_compactSpace.1 (matrix_linear_exists_lem_198 (F.form s hs))
  have H := artin_galois_prop_lem_1672 pt (p := p) hp matrix_linear_eq_lem_6810 (F.form s hs)
  have H₀ (x : matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s)) : IsDiffMemPred (chartAt (E n) x) := (H _).2 fun x' m => ⟨_, hp x x' m⟩
  have L (x : matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s)) := fl n N (p x) (p x) _ (hp x x (hc x)).2.self_of_nhds.1
  exact ⟨⟨matrix_linear_iff_of_submodule_lem_24 '' cone_2 (G s), H₀, fun x => norm_ne_zero_of_deriv_inj_lem (p x) (chartAt (E n) x x), fun x => (L x).2.1, fun x => ⟨c x, tensorLiouvilleDef_76 (p x), H₀ x, hc x, by
    filter_upwards [(L x).2.2.1, schemes_curves_exists_lem_122 pt (p := p) hp fl (hp x x (hc x))] with y u v
    rw [v]
    exact u⟩⟩, Subtype.val, F.form s hs, ln, H, fun _ _ _ _ h => schemes_curves_exists_lem_122 pt (p := p) hp fl h⟩
end ProjectiveVarieties.CoreArithmeticNs3214
