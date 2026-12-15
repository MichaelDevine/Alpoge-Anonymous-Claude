import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs10
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric Filter Topology K
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open ComplexAnalyticNs6.ComplexAnalyticNs144 (matrix_linear_prop_of_mvpoly_poly_lem_16)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {R b : ℕ}

def polynomial_rings_eq_lem_5700 (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : ComplexAnalyticNs30 D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.matrix_linear_eq_lem_6810.1 _ m) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    matrix_linear_eq_lem_6810 := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.matrix_linear_eq_lem_6810.2⟩
    cr := fun v m => ComplexAnalyticNs6.ComplexAnalyticNs144.sumDef L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    artin_galois_prop_lem_1672 := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (matrix_linear_prop_of_mvpoly_poly_lem_16 g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (arithmeticAction γ (c.pt v))) (f := g.mulVec) (c.artin_galois_prop_lem_1672 γ k _ m) (matrix_linear_prop_of_mvpoly_poly_lem_16 g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem polynomial_rings_prop_of_matrix_det_lem_6 (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : ArtinGaloisNs818 D R) : ∃ c : ComplexAnalyticNs30 D, IsArtinGaloisEqPred1018 ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := MatrixLinearNs1216.PolynomialRingsNs1260.norm_exists_lem_134 D
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (ncard_abs_exists_lem_8 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h.1 (j := 100)) (absDef (coreArithmeticDef_2880 h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := polynomial_rings_prop_of_matrix_det_lem_6 c B m
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at a
  exact ⟨polynomial_rings_eq_lem_5700 c g g' e, fun j => ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 1) (k := 105) ▸ (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 _ _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem G.diff_deriv_eq_lem (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.convex_measure_mem_lem_12 (h : G c v y) : v ∈ c.Ω := h.diff_deriv_eq_lem ▸ (c.bij.2 y h.1).1
theorem G.IsConvexMeasureExistsPred2 (h : G c v y) : c.pt v = y := h.diff_deriv_eq_lem ▸ (c.bij.2 y h.1).2.1
theorem complex_analytic_mem_lem_60 (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem complex_analytic_eq_lem_290 (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := complex_analytic_mem_lem_60 (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem complex_analytic_eq_lem_530 {s : Sc} {j : ℕ} (h : IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 j) c.B) : K.LinearRecurrenceNs138 ℝ s c.B (j + 1) :=
  ⟨fun y => (K.LinearRecurrenceNs138.convexMeasureDef_16 (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] [u : complexAnalyticDef_62 s D j] [K.LinearRecurrenceNs138 ℝ s c.B k]
instance h_step_hyp_55348 : CoreArithmeticNs1070 s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem complex_analytic_mem_lem_118 : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : (Fin c.N → ℂ) × IsPolynomialRingsEqPred490 D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : (Fin c.N → ℂ) × IsPolynomialRingsEqPred490 D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance derivSumDef_2 {α : Type} [MatrixLinearNs44 ℝ α] {f : α → Fin c.N → ℂ} {g : α → IsPolynomialRingsEqPred490 D.n ℝ} {i l : ℕ} [PolynomialRingsNs782 ℝ s f i] [PolynomialRingsNs782 ℝ s g l] :
    CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := complex_analytic_mem_lem_118.comp₂ (S := fun _ => G c) α f g i l
end

theorem IsSumZmodLePred8 {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem matrix_linear_exists_lem_198 (D : PolynomialRingsNs280) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.matrix_linear_eq_lem_10916 _ D.L _ D.mem).2.2.2.1

variable (c)
theorem absDef_32 : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.convex_measure_mem_lem_12).trans l
theorem abelian_heights_eq_lem_14 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.matrix_linear_eq_lem_6810.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.IsConvexMeasureExistsPred2 ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.convex_measure_mem_lem_12)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (matrix_linear_exists_lem_198 D t).image_of_continuousOn (c.matrix_linear_eq_lem_6810.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [IsSumZmodLePred8 k.cthickening (c.matrix_linear_eq_lem_6810.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.diff_deriv_eq_lem⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, complex_analytic_eq_lem_290 (s p'), m.IsConvexMeasureExistsPred2 ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem matrix_linear_eq_lem_9940 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [IsSumZmodLePred8 (matrix_linear_exists_lem_198 D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _) (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022 m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.convex_measure_mem_lem_12) (hC v m.convex_measure_mem_lem_12)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.diff_deriv_eq_lem, m'.diff_deriv_eq_lem] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] [complexAnalyticDef_62 s D 0] [K.LinearRecurrenceNs138 ℝ s c.B 1]
theorem convex_measure_eq_zero_lem_18 : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := matrix_linear_prop_lem_1002 s 99
theorem convexMeasureDef_34 : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := polynomial_rings_mem_lem_620 s 99
theorem deriv_eq_lem_18 : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  polynomial_rings_mem_lem_620 s 99
theorem combinatorics_graph_eq_lem_46 : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := polynomial_rings_mem_lem_620 s 99
end

theorem complex_analytic_eq_lem_4 (h : ArtinGaloisNs818 D R) (a : IsArtinGaloisEqPred1018 ℂ R c.B) (l : A 100 R ≤ b) : CoreArithmeticNs812 D b c := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  have := complex_analytic_eq_lem_530 (s := coreArithmeticDef_2880 h.1) (j := 0) a
  have B := ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l
  refine ⟨matrix_le_lem_198 a ((ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨core_arithmetic_eventually_lem_98 B (convex_measure_eq_zero_lem_18 c (s := coreArithmeticDef_2880 h.1)) (absDef_32 c) l' le_rfl _ y (complex_analytic_mem_lem_60 m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have abelianHeightsDef_526 := one_pos.trans_le r
    refine core_arithmetic_prop_lem_1082 B (convexMeasureDef_34 c (s := coreArithmeticDef_2880 h.1)) (abelian_heights_eq_lem_14 c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (complex_analytic_eq_lem_290 (s (mem_ball_self (inv_pos.2 abelianHeightsDef_526)))) fun w q => ⟨_, complex_analytic_eq_lem_290 (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' abelianHeightsDef_526]
  · obtain ⟨x, m', k⟩ := core_arithmetic_prop_lem_1082 B (deriv_eq_lem_18 c (s := coreArithmeticDef_2880 h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := mvpoly_poly_coeff_ne_zero_lem b y) le_rfl _ y (complex_analytic_mem_lem_60 m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' norm_le_lem_444] at q)
    exact ⟨m'.convex_measure_mem_lem_12, m'.IsConvexMeasureExistsPred2 ▸ k⟩
  · exact core_arithmetic_prop_lem_1082 B (combinatorics_graph_eq_lem_46 c (s := coreArithmeticDef_2880 h.1)) (matrix_linear_eq_lem_9940 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := mvpoly_poly_coeff_ne_zero_lem b y) le_rfl _ y (complex_analytic_mem_lem_60 m) le_rfl _ x (complex_analytic_mem_lem_60 m')

theorem complex_analytic_eq_lem_92 (h : ArtinGaloisNs818 D R) (l : A 206 R ≤ b) : IsComplexAnalyticExistsPred38 D R b :=
  ⟨(small h).imp fun c a => complex_analytic_eq_lem_4 c (matrix_linear_le_lem_2262 h (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) a (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le l), fun c a => complex_analytic_eq_lem_4 c h a ((ArtinGaloisNs2270.up le_rfl).trans l)⟩
theorem norm_exists_lem_134 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsDiffExistsPred10 (IsCombinatoricsGraphLePred60 F) := fun _ R _ h l => complex_analytic_eq_lem_92 h ((core_arithmetic_le_lem_2526 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs10
