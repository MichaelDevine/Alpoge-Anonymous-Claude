import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma tensor_liouville_eq_lem_242 (a b : ℝ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_norm_eq_lem_52 : complexAnalyticDef_42 0 = 1 := by simp [complexAnalyticDef_42]

private lemma matrix_linear_exists_lem_122 (n : ℕ) (t : ℝ) : complexAnalyticDef_42 (n * t) = complexAnalyticDef_42 t ^ n := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma matrix_linear_eq_lem_4312 {t : ℝ} (h : complexAnalyticDef_42 t = 1) : ∃ n : ℤ, t = n := by
  unfold complexAnalyticDef_42 at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma matrix_linear_eq_of_matrix_lem_854 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E (x + y) z = artinGaloisDef_26 E x z + artinGaloisDef_26 E y z := by
  simp [artinGaloisDef_26, add_dotProduct]

private lemma matrix_linear_eq_of_matrix_lem_1306 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    artinGaloisDef_26 E x (y + z) = artinGaloisDef_26 E x y + artinGaloisDef_26 E x z := by
  simp [artinGaloisDef_26, mulVec_add, dotProduct_add]

private lemma matrix_eq_lem_1136 (E : Matrix ι ι ℤ) (x z : ι → ℝ) : artinGaloisDef_26 E (-x) z = -artinGaloisDef_26 E x z := by
  simp [artinGaloisDef_26]

private lemma matrix_linear_eq_of_matrix_lem_992 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : artinGaloisDef_26 E x y = -artinGaloisDef_26 E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold artinGaloisDef_26
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma matrix_linear_eq_zero_of_matrix_lem_38 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : artinGaloisDef_26 E x x = 0 := by
  have := matrix_linear_eq_of_matrix_lem_992 hE x x; linarith

private lemma matrix_linear_prop_of_matrix_lem_270 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [matrix_linear_eq_of_matrix_lem_854, hm, hn]; push_cast; ring⟩

private lemma matrix_linear_prop_of_matrix_lem_94 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [matrix_eq_lem_1136, hm]; push_cast; ring⟩

private def mvpolyPolyDef_18 (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := complexAnalyticDef_42 (artinGaloisDef_26 E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma matrix_linear_eq_of_submodule_matrix_lem_4 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (mvpolyPolyDef_18 E W w).comp (mvpolyPolyDef_18 E W w') = complexAnalyticDef_42 (artinGaloisDef_26 E w' w) • (mvpolyPolyDef_18 E W w').comp (mvpolyPolyDef_18 E W w) := by
  ext F p
  simp only [mvpolyPolyDef_18, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : complexAnalyticDef_42 (artinGaloisDef_26 E w p / 2) * complexAnalyticDef_42 (artinGaloisDef_26 E w' (p + w) / 2) =
      complexAnalyticDef_42 (artinGaloisDef_26 E w' w) * (complexAnalyticDef_42 (artinGaloisDef_26 E w' p / 2) * complexAnalyticDef_42 (artinGaloisDef_26 E w (p + w') / 2)) := by
    rw [← tensor_liouville_eq_lem_242, ← tensor_liouville_eq_lem_242, ← tensor_liouville_eq_lem_242]
    congr 1
    rw [matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_of_matrix_lem_992 hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma matrix_linear_eq_of_submodule_matrix_lem_26 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (mvpolyPolyDef_18 E W w).comp (mvpolyPolyDef_18 E W (-w)) = LinearMap.id := by
  ext F p
  simp only [mvpolyPolyDef_18, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← tensor_liouville_eq_lem_242, matrix_eq_lem_1136, matrix_linear_eq_of_matrix_lem_1306, matrix_linear_eq_zero_of_matrix_lem_38 hE]
  have : artinGaloisDef_26 E w p / 2 + -(artinGaloisDef_26 E w p + 0) / 2 = 0 := by ring
  rw [this, exp_norm_eq_lem_52, one_mul]

private lemma matrix_linear_eq_of_submodule_matrix_lem_36 {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (h_le_hyp_5486 : ∀ y z (f : (ι → ℝ) → ℂ), SchemesCurvesNs116 E y (SchemesCurvesNs116 E z f) = complexAnalyticDef_42 (artinGaloisDef_26 E z y / 2) • SchemesCurvesNs116 E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    mvpolyPolyDef_18 E W w (fun x : W => SchemesCurvesNs116 E y θ x) = complexAnalyticDef_42 (artinGaloisDef_26 E y w / 2) • fun x : W => SchemesCurvesNs116 E (w + y) θ x := by
  funext p
  have h := congrFun (h_le_hyp_5486 w y θ) p
  simp only [mvpolyPolyDef_18, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem matrix_linear_eq_lem_13562 : CombinatoricsGraphNs6 → PolynomialRingsNs2338 := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ h_lin_indep_not_hyp
  have h_le_hyp_5486 := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => SchemesCurvesNs116 E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, h_step_hyp_51856, h_eq_hyp_8328, h_eq_hyp_1432⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => h_step_hyp_51856 (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := h_lin_indep_not_hyp (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (h_eq_hyp_1432.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← h_eq_hyp_8328, rank_span_set h_eq_hyp_1432]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, SchemesCurvesNs116, artinGaloisDef_26, complexAnalyticDef_42] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' h_deg_hyp_22 h_step_hyp_40816
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, mvpolyPolyDef_18 E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (mvpolyPolyDef_18 E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, matrix_linear_eq_of_submodule_matrix_lem_36 h_le_hyp_5486]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, matrix_linear_prop_of_matrix_lem_270 hu y.2⟩, rfl⟩)
    exact hle hF
  have diff_det_eq_of_matrix_lem_6 : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((mvpolyPolyDef_18 E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have h_eq_hyp_2426 : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact matrix_linear_prop_of_matrix_lem_94 hu
    have h : ((mvpolyPolyDef_18 E W u).restrict (hmaps u hu)).comp ((mvpolyPolyDef_18 E W (-u)).restrict (hmaps (-u) h_eq_hyp_2426))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (matrix_linear_eq_of_submodule_matrix_lem_26 hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((mvpolyPolyDef_18 E W a).restrict (hmaps a h_deg_hyp_22)).comp ((mvpolyPolyDef_18 E W a').restrict (hmaps a' h_step_hyp_40816))
      = complexAnalyticDef_42 (artinGaloisDef_26 E w' w) • ((mvpolyPolyDef_18 E W a').restrict (hmaps a' h_step_hyp_40816)).comp
        ((mvpolyPolyDef_18 E W a).restrict (hmaps a h_deg_hyp_22)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (matrix_linear_eq_of_submodule_matrix_lem_4 hE a a') F
  have deriv_coeff_nat_deg_le_lem_6 : complexAnalyticDef_42 (artinGaloisDef_26 E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have coeff_ne_zero_of_val_lem := mul_ne_zero (diff_det_eq_of_matrix_lem_6 a h_deg_hyp_22) (diff_det_eq_of_matrix_lem_6 a' h_step_hyp_40816)
    refine mul_right_cancel₀ coeff_ne_zero_of_val_lem ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := matrix_linear_eq_lem_4312 ((matrix_linear_exists_lem_122 _ _).trans deriv_coeff_nat_deg_le_lem_6)
  refine ⟨-n, ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_992 hE w w', mul_neg, hn]
  push_cast
  ring

end MatrixLinearNs790
