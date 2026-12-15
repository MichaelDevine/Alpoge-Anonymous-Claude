import Proofs.MatrixLinear.MatrixLinearNs44CoreArithmetic934
import Proofs.CoreArithmetic.PureShimuraMvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open CoreArithmeticNs192.PolynomialRingsNs1144 (core_arithmetic_subset_lem_24)
variable {D D' E : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {𝓕 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)} (v : ConvexMeasureNs1330)
include v

theorem ConvexMeasureSitesNs.polynomial_rings_eq_lem_3068 (h : ConvexMeasureSitesNs D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (arithmeticAction γ p) ≤ D.sd p :=
  have k := h.mvpoly_poly_le_of_submodule_lem _ p (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 u))
  (h.matrix_linear_le_lem_1994 v (h.submodule_lt_lem v u).1.1 (h.core_arithmetic_eq_lem_90 k.1.1 g (h.submodule_lt_lem v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearStruct24 e) (u : x ∈ D.X)
include h u
theorem matrix_linear_eq_lem_2740 {K y z} (k : D'.ArtinGaloisNs1668 K y) (m : z ∈ D'.submoduleAbsDef K y) : E.sd (tendstoDef_18 e x z) ≤ E.sd (tendstoDef_18 e x y) + D'.finrankDef_12 K y := by
  have r : matrixLinearDef_666 (K.map ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.inr ℚ _ _))) = (matrixLinearDef_666 K).map ((coreArithmeticDef_2656 ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [matrixLinearDef_666, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (core_arithmetic_eq_lem_21598 0 a).trans (congrArg (tendstoDef_18 e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.ArtinGaloisNs1668 (K.map ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.inr ℚ _ _))) (tendstoDef_18 e x y) := ⟨(core_arithmetic_iff_lem_788 h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((core_arithmetic_eq_lem_24304 h 0 0 a b).trans (congrArg (tendstoDef_18 e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.submodule_iff_lem_144 i)
    exact r.ge ⟨_, L.matrix_linear_mem_of_submodule_lem_232 k.2.2 b j, o ▸ ((core_arithmetic_eq_lem_24304 h x 0 y b).trans (congrArg (tendstoDef_18 e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.val_fld_5530 E _ _).2 n
  have w : tendstoDef_18 e x z ∈ E.submoduleAbsDef _ (tendstoDef_18 e x y) := ⟨(core_arithmetic_iff_lem_788 h x z).2 ⟨u, m.1⟩, L.matrix_linear_iff_lem_238.2 (le_sup_left (b := E.submoduleDef_14 (tendstoDef_18 e x y)))
    (r.ge ⟨_, m.2, ((core_arithmetic_eq_lem_4378 _ _ _ _).trans (congrArg (tendstoDef_18 e · _) (sub_self x))).symm⟩)⟩
  have c := (finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 (((v.val_fld_5530 E _ _).1 a).1 _ w))).trans ((v.val_fld_3436 E _ _ (L.abelian_heights_eq_lem_404 a)).1 _ w).2.le
  have d : E.finrankDef_12 (K.map ((coreArithmeticDef_2656 ℚ e).comp (LinearMap.inr ℚ _ _))) (tendstoDef_18 e x y) ≤ D'.finrankDef_12 K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((coreArithmeticDef_2656 ℝ e).comp (LinearMap.inr ℝ _ _)) (matrixLinearDef_666 K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((matrix_linear_iff_lem_356 h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem witt_subspace_eq_lem_578 (zp : ZilberPink) {Γ' Δ 𝓕' 𝓖} (g : IsMatrixLinearIffPred64 e Γ Γ' Δ) (a : ConvexMeasureSitesNs D Γ 𝓕) (a' : ConvexMeasureSitesNs D' Γ' 𝓕') (b : ConvexMeasureSitesNs E Δ 𝓖) {V S}
    (w : MatrixLinearNs2372.F.Subvariety D'.X 𝓕' V) (l : ∀ U y, D'.ArtinGaloisNs1668 U y → V ⊆ abelian_heights_le_lem_94 Γ' (D'.submoduleAbsDef U y) → S ⊆ abelian_heights_le_lem_94 Γ' (D'.submoduleAbsDef U y)) :
    ∃ W, MatrixLinearNs2372.F.Closed2 D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.ArtinGaloisNs1668 U y ∧ T = abelian_heights_le_lem_94 Γ' (D'.submoduleAbsDef U y)) →
      (T ∩ IsSubmoduleAbsExistsPred72 D'.L D.L x).Nonempty → MatrixLinearNs2372.F.dim D'.X 𝓕' V + MatrixLinearNs2372.F.dim D'.X 𝓕' T < MatrixLinearNs2372.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := matrix_linear_le_lem_1024 v h g a a' b u w
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := b.IsTensorLiouvilleLtPred v zp s
  refine ⟨_, matrix_linear_eq_lem_10638 h v g a' b matrix_linear_mem_lem_1776 u, fun l => matrix_linear_ne_zero_lem_38 (s2 Z matrix_linear_mem_lem_1776 l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra h_val_hyp_172
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, tendstoDef_18 e x y ∈ artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V := fun y m => polynomial_rings_mem_lem_214.2 ⟨polynomial_rings_mem_lem_546 _ _ rfl, m⟩
  have linear_recurrence_eq_lem_476 := matrix_linear_mem_lem_616 _ (o _ y2) h_val_hyp_172
  rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 b.n t] at linear_recurrence_eq_lem_476
  obtain ⟨G, m, rfl, c⟩ := sum_eq_lem_20 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 m)).2, matrix_linear_eq_lem_12734 h m] at linear_recurrence_eq_lem_476
  rw [(a'.mvpoly_poly_le_of_submodule_lem _ _ k).2] at d
  have linear_recurrence_eq_lem_486 : D.sd x ≤ _ := finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 h m))
  have linear_recurrence_eq_lem_500 := (matrix_linear_le_lem_2452 v.n1 a'.n (l _ _ (matrix_linear_eq_lem_9980 h m).1 c)).trans (a'.mvpoly_poly_le_of_submodule_lem _ _ (matrix_linear_eq_lem_9980 h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (tendstoDef_18 e x (arithmeticAction γ y)) ≤ E.sd (tendstoDef_18 e x y) := fun γ i y j => by
    have := b.polynomial_rings_eq_lem_3068 v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((core_arithmetic_iff_lem_788 h x y).2 ⟨u, j⟩)
    rwa [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_248] at this
  have linear_recurrence_eq_lem_320 := mv γ i' q j'.1
  have linear_recurrence_eq_lem_844 := mv _ (inv_mem i) _ (polynomial_rings_mem_lem_578 v.lv (a'.g1 i) j.1)
  have linear_recurrence_eq_lem_372 := matrix_linear_le_lem_394 h u (polynomial_rings_mem_lem_578 v.lv (a'.g1 i) j.1) f
  obtain ⟨n, core_arithmetic_le_of_matrix_zmod_lem⟩ := (v.val_fld_3436 D' K y k).1 p j
  have core_arithmetic_eq_lem_21820 := matrix_linear_eq_lem_2740 v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [matrix_linear_eq_lem_4446] at linear_recurrence_eq_lem_844
  omega
omit h u in
theorem matrix_linear_eq_lem_9666 (zp : ZilberPink) (h : ConvexMeasureSitesNs D Γ 𝓕) : IsAbsExistsPred352 D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, combinatorics_graph_eq_lem_5482⟩ := matrix_eq_lem_36 ⟨m, L', P, p⟩ D
  have a := artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := matrix_linear_exists_lem_410 combinatorics_graph_eq_lem_5482 v a h.ar
  unfold Subvariety at w
  unfold IsMatrixLinearExistsPred398 at s ⊢
  unfold dim chains_2 Subvariety
  rw [h.e] at w ⊢
  rw [matrix_linear_mem_lem_198] at s ⊢
  exact witt_subspace_eq_lem_578 v combinatorics_graph_eq_lem_5482 (ArtinGaloisStruct12 _) zp g (polynomial_rings_prop_lem_952 v a) h (polynomial_rings_prop_lem_952 v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end PureShimura.MatrixLinearNs44
