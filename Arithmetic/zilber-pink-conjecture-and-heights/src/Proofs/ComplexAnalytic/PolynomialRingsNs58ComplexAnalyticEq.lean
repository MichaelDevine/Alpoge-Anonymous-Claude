import Proofs.MatrixLinear.PolynomialRingsNs58SchemesCurvesNs450
import Proofs.CoreArithmetic.CoreArithmeticGenNsGenArtinGaloisSubset
import Proofs.CoreArithmetic.OptimalSubvarieties

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem complex_analytic_eq_lem_788 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + (n + 1))} (hT : T ∈ absDef_574 g (n + 1)) (t : ℂ) (k : tensorLiouvilleDef_74 g (n + 1) M) :
    co M (T + combinatoricsGraphDef_12 g n t) k = ex ((suppCoeffDef k.1 0 : ℂ) * (t * suppCoeffDef k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_mem_lem_2696 l hT (matrix_linear_le_lem_556 (n := n) t)
  rw [combinatoricsGraphDef_12, (((mvpoly_poly_eq_lem_1986 g _).1 _ c1).2.2.2 M k).1, (((mvpoly_poly_eq_lem_1986 g _).1 _ hT).2.2.2 M k).1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, add_mulVec, dotProduct_add,
    add_div, core_arithmetic_eq_lem_20760, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem complex_analytic_iff_lem_20 (l : coreArithmeticDef_1042) {T T' : ArtinGaloisNs1088 (g + (n + 1))} (hT : T ∈ absDef_574 g (n + 1)) :
    T' ∈ submoduleAbsDef (subsetEqualIndicator g (submoduleDef_44 n)) T ↔ ∃ t, T' = T + combinatoricsGraphDef_12 g n t := by
  rw [(((l.val_fld_3830 g _).2.2 T hT).2.2.2.2.2 _ matrix_linear_mem_lem_44).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := matrix_linear_eq_lem_10138.1 a; ⟨t, by rw [b, combinatoricsGraphDef_12, e]⟩, fun ⟨t, e⟩ => ⟨_, matrix_linear_eq_lem_10138.2 ⟨t, rfl⟩, e⟩⟩
theorem analytic_eq_lem_12 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + (n + 1))} (hT : T ∈ absDef_574 g (n + 1)) {f : ArtinGaloisNs1088 (g + (n + 1)) → ℂ}
    (hf : f ∈ F.polynomial_rings_iff_lem_218 (co M)) : AnalyticOnNhd ℂ (fun t => f (T + combinatoricsGraphDef_12 g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => mvpoly_poly_eq_lem_680 (fun i => ?_) P
  simp only [complex_analytic_eq_lem_788 l mvpoly_poly_eq_lem_1986 hT, ex]
  fun_prop
theorem finrank_iff_lem_10 : Module.finrank ℚ (submoduleDef_44 n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯)
  {D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)} {D₀ : TensorLiouvilleNs16 g (n + 1) M ⊥}
include b hg in
theorem linear_recurrence_iff_lem_94 {W : Set (ArtinGaloisNs1088 (g + (n + 1)))} : F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 W ↔
    F.Closed2 (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W ∧ ∀ T ∈ W, submoduleAbsDef (subsetEqualIndicator g (submoduleDef_44 n)) T ⊆ W := by
  have := ((b.val_fld_6416 g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem complex_analytic_eq_lem_128 {W : Set (ArtinGaloisNs1088 (g + (n + 1)))} (h : F.Subvariety (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 W) :
    F.Subvariety (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W ∧
      F.dim (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W = F.dim (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 W + 1 := by
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  obtain ⟨c1, c2⟩ := (linear_recurrence_iff_lem_94 b hg).1 h.1
  have core : ∀ Y, F.Closed2 (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) Y →
      F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 {T ∈ absDef_574 g (n + 1) | ∀ t, T + combinatoricsGraphDef_12 g n t ∈ Y} := fun Y abelianHeightsDef_244 =>
    (linear_recurrence_iff_lem_94 b hg).2 ⟨core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun T hT matrix_linear_mem_lem_2576 => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => matrix_linear_mem_lem_2576 ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := polynomial_rings_exists_lem_650 (abs_mem_lem_338 (a := fun T => T + combinatoricsGraphDef_12 g n t) (fun T h => matrix_linear_mem_lem_548 H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (complex_analytic_eq_lem_788 l b.hB1 h t)⟩) abelianHeightsDef_244) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (complex_analytic_iff_lem_20 l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [matrix_linear_eq_lem_6334 H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : ArtinGaloisNs1088 (g + (n + 1)), T + combinatoricsGraphDef_12 g n 0 = T := fun T => by
    rw [combinatoricsGraphDef_12, zero_smul, show IsMatrixCoeffMatrixEqZeroPred g (0 : ArtinGaloisNs1088 (n + 1)) = 0 from (matrixLinearDef_1476 g _).map_zero, add_zero]
  have schemesCurvesDef_666 : F.Subvariety (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W := ⟨c1, h.2.1, fun Y Z abelianHeightsDef_244 matrixLinearDef_836 s => by
    refine (h.2.2 _ _ (core Y abelianHeightsDef_244) (core Z matrixLinearDef_836) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := computable_eq_lem_108 c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := polynomial_rings_exists_lem_650 abelianHeightsDef_244 (matrix_linear_mem_lem_548 H m t) ht
    obtain ⟨f', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := polynomial_rings_exists_lem_650 matrixLinearDef_836 (matrix_linear_mem_lem_548 H m u) hu
    exact ((analytic_eq_lem_12 l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (analytic_eq_lem_12 l b.hB1 m core_arithmetic_le_lem_1694) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((complex_analytic_iff_lem_20 l m).2 ⟨w, rfl⟩))).imp (core_arithmetic_le_lem_5742 _) (y2 _))) isPreconnected_univ).elim
      (fun e => core_arithmetic_le_lem_5916 (e t trivial)) fun e => h_val_hyp_172 (e u trivial)⟩
  refine ⟨schemesCurvesDef_666, ?_⟩
  obtain ⟨⟨h_step_hyp_59978, finrankDef_12⟩, polynomial_rings_prop_lem_664⟩ := b.val_fld_2890 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.val_fld_1230 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem⟩ := tensor_liouville_exists_lem_94 s
  have IsTensorLiouvilleLePred : F.Closed2 (absDef_574 g (n + 1)) (F.IsMvpolyPolyCoeffExistsPred32 D.θ K) W := polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem) hs
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := (b.val_fld_6416 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.val_fld_3504 _ _ _ _ _ finrankDef_12).1 W K schemesCurvesDef_666 (Set.countable_coe_iff.1 linear_recurrence_eq_lem_320)
  have m := computable_eq_lem_108 c1 p1
  have e1 : F.core_arithmetic_eq_lem_236 (absDef_574 g (n + 1)) (co M) K p = W := (abs_eq_lem_836 ((core_arithmetic_exists_lem_182 W).1 IsTensorLiouvilleLePred).1 p1).antisymm p2
  have e2 : D.core_arithmetic_eq_lem_236 K p = W := (abs_eq_lem_836 IsTensorLiouvilleLePred p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (witt_subspace_eq_lem_336 hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (finrankDef_12.ne p m)
  have matrix_linear_eq_lem_9940 := (((G.f.val_fld_3504 _ _ _ _ _ finrankDef_12).2 polynomial_rings_prop_lem_664 K linear_recurrence_eq_lem_500 p m).2 c₀ h₀).2
  have matrix_linear_eq_lem_662 := (matrix_linear_ne_zero_lem_334 p m).2.2.1 linear_recurrence_eq_lem_500
  have matrix_linear_eq_lem_8308 := (matrix_linear_ne_zero_lem_334 p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at matrix_linear_eq_lem_9940
  rw [e2] at matrix_linear_eq_lem_662
  rw [finrank_iff_lem_10] at matrix_linear_eq_lem_8308
  rw [matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_8308]
  exact eq_of_forall_le_iff fun j => (matrix_linear_eq_lem_9940 j).trans ((k.hRK _ _ K _ _ (finrankDef_12.ne p m) (finrankDef_12.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem complex_analytic_prop_lem_118 {S : Set (ArtinGaloisNs1088 (g + (n + 1)))} (h : D₀.PolynomialRingsNs272 S) {x : ArtinGaloisNs1088 (g + (n + 1))} (hx : x ∈ absDef_574 g (n + 1))
    (s : submoduleAbsDef (subsetEqualIndicator g (submoduleDef_44 n)) x ⊆ S) : D.PolynomialRingsNs272 S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.val_fld_3830 g _).2.2 x hx).2.2.2.2.2 _ matrix_linear_mem_lem_44
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.val_fld_3120 g _ _ x nu
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, -, core_arithmetic_le_lem_1704⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.val_fld_6568 g _ _ Dc Φ ((fun γ : IsMultiplicativeSpectrumPoint (g + (n + 1)) => arithmeticAction γ.1 '' submoduleAbsDef 𝔥 T) '' (artin_galois_eq_lem_4852 g (n + 1) M : Set _))
    matrix_linear_le_lem_2040 (polynomial_rings_le_lem_1078.isConnected ⟨0, core_arithmetic_le_lem_1400⟩) ch.matrix_linear_eq_lem_6810 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := matrix_linear_exists_lem_996 G γ 𝔥
      obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38, -⟩ := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, matrix_linear_mem_lem_1776 (a.matrix_linear_prop_lem_2132 l), matrix_linear_ne_zero_lem_38⟩) (by rw [core_arithmetic_le_lem_1704]; exact fun _ h => h.1)
    ⟨0, core_arithmetic_le_lem_1400, Filter.mem_of_superset (matrix_linear_le_lem_2040.mem_nhds core_arithmetic_le_lem_1400) fun w hw => by
      obtain ⟨γ, hγ, T', x1, core_arithmetic_le_lem_5742⟩ := s (core_arithmetic_le_lem_1704 ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, core_arithmetic_le_lem_5742.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨-, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l hγ) cl).2.2 _ a.1
  simp only [core_arithmetic_le_lem_1704, matrix_linear_ne_zero_lem_38] at y
  have matrixDef_332 := (matrix_linear_mem_lem_1776 a).artin_galois_iff_lem_678.1 (y (matrix_linear_mem_lem_1500 _ hx))
  rw [← (matrix_linear_mem_lem_1776 a).closed_eq_lem_28 matrixDef_332] at y
  refine ⟨𝔥, T, a, (matrix_linear_dvd_lem_14 G l (matrix_linear_eq_lem_3084 l (tensor_liouville_eq_lem_816 l hγ)) (artin_galois_eq_lem_822 γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.val_fld_388 g _).2.2.1 _ A).1 hA
  have e1 := ((l.val_fld_546 g _ _ x nu).2.2.2.1 𝔩 (matrixDef_332.matrix_linear_prop_lem_2132 l)).2.2.1
  have e2 : submodule_abs_mem_lem_20 (subsetEqualIndicator g (submoduleDef_44 n) ⊓ 𝔩) x = submodule_abs_mem_lem_20 (subsetEqualIndicator g (submoduleDef_44 n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (tensor_liouville_le_lem_246 l nu (matrixDef_332.matrix_linear_prop_lem_2132 l) y)
  exact (l.val_fld_546 g _ 𝔩 x (matrixDef_332.matrix_linear_prop_lem_2132 l)).2.2.2.2 Y ((e2.ge.trans e1.le) (submodule_mem_lem_160 hY x)).2
include G l k b hg in
theorem abs_subset_lem_30 (sp : D.Spec) (matrix_linear_le_lem_1054 : F.IsAbsExistsPred300 (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) D₀.PolynomialRingsNs272) {V W : Set (ArtinGaloisNs1088 (g + (n + 1)))}
    (coreArithmeticDef_800 : F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 V) (o : F.Optimal (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 D.PolynomialRingsNs272 V W) :
    F.Optimal (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) D₀.PolynomialRingsNs272 V W ∧ {S | D₀.PolynomialRingsNs272 S ∧ W ⊆ S} = {S | D.PolynomialRingsNs272 S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.PolynomialRingsNs272 S ∧ W' ⊆ S} = {S | D.PolynomialRingsNs272 S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => complex_analytic_prop_lem_118 G l a (computable_eq_lem_108 o.1.1 hx) ((((linear_recurrence_iff_lem_94 b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (combinatorics_graph_le_of_card_lem bot_le).trans u, e⟩⟩
  obtain ⟨⟨h_step_hyp_59978, finrankDef_12⟩, polynomial_rings_prop_lem_664⟩ := b.val_fld_2890 g (n + 1) M c 𝒯 hg
  have no := (G.f.val_fld_4112 _ _ _ _ _ finrankDef_12).1
  obtain ⟨s1, s2⟩ := complex_analytic_eq_lem_128 G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.val_fld_1230 _ _ _ D.θ).1 V coreArithmeticDef_800).1
  obtain ⟨_, _, K, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem⟩ := tensor_liouville_exists_lem_94 s
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := (b.val_fld_6416 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.val_fld_3504 _ _ _ _ _ finrankDef_12).1 W' K abelianHeightsDef_260 (Set.countable_coe_iff.1 linear_recurrence_eq_lem_320)
  have core_arithmetic_le_lem_1694 : W' ⊆ D.core_arithmetic_eq_lem_236 K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (witt_subspace_eq_lem_336 hf)⟩
  have y2 := ((G.f.val_fld_3504 _ _ _ D.θ D.𝒯 D.model).2 (b.val_fld_6416 g _ M c 𝒯 hg _ D).1 K linear_recurrence_eq_lem_500 p (computable_eq_lem_108 abelianHeightsDef_260.1 p1)).1
  have h_val_hyp_172 := o.2.2 _ y2 (complexAnalyticDef_38.trans_subset core_arithmetic_le_lem_1694) (abs_eq_lem_836 (polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem) hs) (complexAnalyticDef_128 p1))
  obtain ⟨S, hS⟩ := matrix_linear_le_lem_1054.2 W s1
  obtain ⟨S', hS'⟩ := matrix_linear_le_lem_1054.2 W' abelianHeightsDef_260
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' complexAnalyticDef_38.subset] at a'
  have a'' : IsLeast {S | D.PolynomialRingsNs272 S ∧ F.core_arithmetic_eq_lem_236 (absDef_574 g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, abs_eq_lem_836 (polynomial_rings_prop_lem_1004 (artin_galois_le_lem_1376 K) (TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, core_arithmetic_le_lem_1694.trans h.2⟩⟩
  have schemesCurvesDef_666 := fun S h => (sp.sub S h).1
  have d1 := (complex_analytic_eq_lem_128 G l k b hg (schemesCurvesDef_666 S a.1.1)).2
  have d2 := (complex_analytic_eq_lem_128 G l k b hg (schemesCurvesDef_666 S' a'.1.1)).2
  have d3 := (complex_analytic_eq_lem_128 G l k b hg y2).2
  have core_arithmetic_le_lem_3474 := (G.f.val_fld_2810 _ _ _ no).2.2.2.1 W' (F.core_arithmetic_eq_lem_236 (absDef_574 g (n + 1)) D.θ K p) core_arithmetic_le_lem_1694
  unfold F.defect at h_val_hyp_172 ⊢
  rw [OptimalSubvarieties.K.CoreArithmeticGenNs.abs_exists_lem_448 (D.polynomial_rings_prop_lem_686 G).bdd schemesCurvesDef_666 a, OptimalSubvarieties.K.CoreArithmeticGenNs.abs_exists_lem_448 (D.polynomial_rings_prop_lem_686 G).bdd schemesCurvesDef_666 a''] at h_val_hyp_172
  rw [OptimalSubvarieties.K.CoreArithmeticGenNs.abs_exists_lem_448 no.bdd matrix_linear_le_lem_1054.1 hS, OptimalSubvarieties.K.CoreArithmeticGenNs.abs_exists_lem_448 no.bdd matrix_linear_le_lem_1054.1 hS']
  omega
end OptimalSubvarieties.PolynomialRingsNs58
