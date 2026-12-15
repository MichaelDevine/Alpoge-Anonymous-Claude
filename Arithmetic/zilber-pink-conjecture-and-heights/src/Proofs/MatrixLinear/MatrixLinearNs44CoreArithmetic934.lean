import Proofs.MatrixLinear.MatrixLinearNs44SubmoduleAbsExists
import Proofs.ArtinGalois.PureShimuraMvpolyPolyAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)
variable {D D' E : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {𝓕 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)} (v : ConvexMeasureNs1330) (zp : ZilberPink)
include v

include zp in
theorem core_arithmetic_prop_lem_934 (h : ConvexMeasureSitesNs D Γ 𝓕) : IsMvpolyPolyAbsExistsPred48 D.L D.y₀ Γ ∧ IsCardAbsExistsPred10 D.L D.y₀ Γ := by
  have k : ∀ V S, MatrixLinearNs2372.F.Subvariety D.X 𝓕 V → IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, MatrixLinearNs2372.F.Closed2 D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, WittSubspaceNs904 D.L D.y₀ Γ T → MatrixLinearNs2372.F.dim D.X 𝓕 V + MatrixLinearNs2372.F.dim D.X 𝓕 T < MatrixLinearNs2372.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.IsTensorLiouvilleLtPred v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.matrix_linear_le_lem_1994 v t u.2
      rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, MatrixLinearNs2372.F.Subvariety D.X 𝓕 V → MatrixLinearNs2372.F.dim D.X 𝓕 V = 1 → IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (IsPolynomialRingsEqPred490 D.n ℝ), F.Finite ∧ ∀ T, WittSubspaceNs904 D.L D.y₀ Γ T → T ⊆ S → MatrixLinearNs2372.F.dim D.X 𝓕 T + 2 ≤ MatrixLinearNs2372.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 h.n (h.IsConvexMeasureExistsPred2 (core_arithmetic_subset_lem_24 w.1 j.1)).1 y.1.1
      (h.matrix_linear_eq_zero_lem_1048 y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold IsMvpolyPolyAbsExistsPred48 IsCardAbsExistsPred10 dim chains_2 Subvariety
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearStruct24 e) {Γ' : Subgroup (matrixLinearDef_768 D'.n)} {Δ : Subgroup (matrixLinearDef_768 E.n)}
  {𝓕' : Set (IsPolynomialRingsEqPred490 D'.n ℝ → ℂ)} {𝓖 : Set (IsPolynomialRingsEqPred490 E.n ℝ → ℂ)} (g : IsMatrixLinearIffPred64 e Γ Γ' Δ) (a : ConvexMeasureSitesNs D Γ 𝓕) (a' : ConvexMeasureSitesNs D' Γ' 𝓕') (b : ConvexMeasureSitesNs E Δ 𝓖)
  {V : Set (IsPolynomialRingsEqPred490 D'.n ℝ)} (u : x ∈ D.X) (w : MatrixLinearNs2372.F.Subvariety D'.X 𝓕' V)
include h g a a' b u w
theorem matrix_linear_le_lem_1024 : MatrixLinearNs2372.F.Subvariety E.X 𝓖 (artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V) ∧ MatrixLinearNs2372.F.dim E.X 𝓖 (artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V) ≤ MatrixLinearNs2372.F.dim D'.X 𝓕' V ∧
    ∀ W, MatrixLinearNs2372.F.Closed2 E.X 𝓖 W → V ⊆ idealIdealDef e x W → artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V ⊆ W := by
  have mv : ∀ W, MatrixLinearNs2372.F.Closed2 E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, tendstoDef_18 e s t ∈ W → tendstoDef_18 e (arithmeticAction γ s) t ∈ W := fun W c γ m s t k => by
    have := b.core_arithmetic_eq_lem_90 c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [core_arithmetic_iff_lem_100, core_arithmetic_eq_lem_248] at this
  have le : ∀ Y W, MatrixLinearNs2372.F.Closed2 E.X 𝓖 W → Y ⊆ idealIdealDef e x W → artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, MatrixLinearNs2372.F.Closed2 E.X 𝓖 W → W ⊆ artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V → W ⊆ artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) (idealIdealDef e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [matrix_linear_eq_lem_4446] at this
    exact polynomial_rings_mem_lem_214.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ abelian_heights_le_lem_94 Γ {x} := polynomial_rings_mem_lem_546 _ _ rfl
  have cl := fun Y => matrix_linear_eq_lem_7424 h v g a a' b (V := Y) (a.IsConvexMeasureExistsPred2 u).1.1
  have s : MatrixLinearNs2372.F.Subvariety E.X 𝓖 (artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, polynomial_rings_mem_lem_214.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (matrix_linear_eq_lem_10638 h v g a' b p u) (matrix_linear_eq_lem_10638 h v g a' b q u) fun y t => l (polynomial_rings_mem_lem_214.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => idealIdealDef e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨matrix_linear_eq_lem_10638 h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (polynomial_rings_mem_lem_214.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (polynomial_rings_mem_lem_214.1 (l t)).2) fun l y t => (polynomial_rings_mem_lem_214.1 (l t)).2
include zp
theorem submodule_eq_lem_454 (d : ∀ W, MatrixLinearNs2372.F.Closed2 D'.X 𝓕' W → {y | E.sd (tendstoDef_18 e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.ArtinGaloisNs1668 U y ∧ V = abelian_heights_le_lem_94 Γ' (D'.submoduleAbsDef U y) := by
  obtain ⟨s, s1, s2⟩ := matrix_linear_le_lem_1024 v h g a a' b u w
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := b.IsTensorLiouvilleLtPred v zp s
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := not_subset.1 fun l => matrix_linear_ne_zero_lem_38 (s2 Z matrix_linear_mem_lem_1776 (d _ (matrix_linear_eq_lem_10638 h v g a' b matrix_linear_mem_lem_1776 u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, tendstoDef_18 e x y ∈ artin_galois_eq_lem_2998 e (abelian_heights_le_lem_94 Γ {x}) V := fun y m => polynomial_rings_mem_lem_214.2 ⟨polynomial_rings_mem_lem_546 _ _ rfl, m⟩
  have k := matrix_linear_mem_lem_616 _ (o y y2) h_val_hyp_172
  rw [abelian_heights_eq_zero_of_mvpoly_poly_lem_4 v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := sum_eq_lem_20 h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 m)).2, matrix_linear_eq_lem_12734 h m] at k
  have : D.sd x ≤ _ := finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 h m))
  have core_arithmetic_le_lem_1694 : E.sd (tendstoDef_18 e x y) ≤ D.sd x := core_arithmetic_le_lem_1694
  obtain ⟨f1, f2⟩ := a'.mvpoly_poly_le_of_submodule_lem _ _ (matrix_linear_eq_lem_9980 h m).1
  exact ⟨_, y, (matrix_linear_eq_lem_9980 h m).1, tot_deg_eq_of_mvpoly_poly_lem_16 v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem matrix_linear_subset_lem_50 {n m : ℕ} (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct m) (P) : matrix_linear_exists_of_coprime_lem_4 L L' P ⊆ IsSubmoduleAbsExistsPred72 L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (PureShimura.L.submodule_iff_lem_198 (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (submoduleMatrixMatrixDef_2 φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (PureShimura.L.matrix_eq_lem_1592 φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem matrix_linear_le_lem_394 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ IsSubmoduleAbsExistsPred72 D'.L D.L x) :
    E.sd (tendstoDef_18 e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (matrix_linear_le_lem_1408 h (G := G.map (coreArithmeticDef_2656 ℚ e)) ⟨(core_arithmetic_iff_lem_788 h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (matrixLinearDef_666 _).comap (coreArithmeticDef_2656 ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((finrank_submodule_le_lem_26 inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (core_arithmetic_eq_lem_24304 h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ matrixLinearDef_666 _) (core_arithmetic_eq_lem_21598 p.1 p.2)).mp (L.submodule_iff_lem_144 ⟨p, s, rfl⟩)
  · suffices k : matrixLinearDef_666 (tensorKronecker e (G.map (coreArithmeticDef_2656 ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [PolynomialRingsNs280.finrankDef_12, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (U := tensorKronecker e (G.map (coreArithmeticDef_2656 ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : p.1 = 0 ∧ p.2 = r := (core_arithmetic_iff_lem_662 _ _ _ _).1 j
      rw [← mvpolyPolyDef_950, ← core_arithmetic_eq_lem_9840]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.matrix_linear_eq_lem_10982 w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem matrix_linear_eq_lem_10776 (h : ConvexMeasureSitesNs D Γ 𝓕) : IsArtinGaloisMemPred36 D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : IsMvpolyPolyEqZeroPred34 D.L D.y₀ Γ (IsSubmoduleAbsExistsPred72 D.L L' P) V → IsMatrixLinearExistsPred398 D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (matrix_linear_subset_lem_50 _ _ P)).trans l), k⟩
  obtain ⟨E, e, combinatorics_graph_eq_lem_5482⟩ := matrix_eq_lem_36 ⟨m, L', P, p⟩ D
  have a := artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := matrix_linear_exists_lem_410 combinatorics_graph_eq_lem_5482 v a h.ar
  unfold Subvariety at w
  unfold IsMvpolyPolyEqZeroPred34 IsMatrixLinearExistsPred398
  rw [h.e] at w ⊢
  rw [matrix_linear_mem_lem_198]
  exact fun d => submodule_eq_lem_454 v zp combinatorics_graph_eq_lem_5482 g (polynomial_rings_prop_lem_952 v a) h (polynomial_rings_prop_lem_952 v b) (ArtinGaloisStruct12 _) w fun W c l => d W c fun y t =>
    l ⟨matrix_linear_le_lem_394 combinatorics_graph_eq_lem_5482 (ArtinGaloisStruct12 _) (core_arithmetic_subset_lem_24 w.1 t.2) t.1, t.2⟩

end PureShimura.MatrixLinearNs44
