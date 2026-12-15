import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.ConvexMeasure.ConvexMeasureNs1884IntegralEq450

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology Arithmetic2.Hyperbolic
open scoped ContDiff

namespace ProjectiveVarieties

namespace ConvexMeasureNs1884
variable {n : ℕ}

theorem log_le_lem_740 (v : Space2 n) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem core_arithmetic_eq_of_matrix_lem_476 (L : IsMatrixExistsPred148) {l : ℝ} (hl : 1 ≤ l) (y : Space2 n) (q v : Space2 (n + 1)) : matrixNormSumDef (T n v) ≤
    (1 + matrixNormSumDef (T n q - y)) ^ 2 * derivDef_60 (fun q : Space2 (n + 1) => l * Real.log (1 + matrixNormSumDef (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (matrixNormSumDef : Space2 n → ℝ) z := fun z => (norm_sum_eq_lem_18.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := deriv_log_eq_lem_2 l (log_le_lem_740 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (matrixNormSumDef : Space2 n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) matrixNormSumDef (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (abelian_heights_le_lem_14 hl (log_le_lem_740 _) (log_le_lem_740 _) (norm_sum_le_lem_88 _ _)).trans_eq (congrArg ((1 + matrixNormSumDef (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem convex_measure_prop_lem_1428 (P : IsConvexMeasureIffPred16) {Ω : Set (Space2 (n + 1))} (o : IsOpen Ω) {W : Space2 (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ ConvexMeasureNs1542 U w ∧ IsConvexMeasureLePred128 U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : IsConvexMeasureLePred104 Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, ConvexMeasureNs1542 U w → ConvexMeasureNs1542 (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨convex_measure_prop_of_cont_lem k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : ConvexMeasureNs1542 Ω W := by
    refine ⟨convex_measure_prop_lem_1312 fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, coreArithmeticDef_426, mU, k, -, e⟩ := h q m
    · exact ⟨_, (coreArithmeticDef_426.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s IsMatrixLinearLePred76 v => ?_
  obtain ⟨U, w, coreArithmeticDef_426, mU, k, core_arithmetic_eq_lem_17954, e⟩ := h q m
  have p' : IsConvexMeasureLePred104 (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w coreArithmeticDef_426 k).1 core_arithmetic_eq_lem_17954).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (coreArithmeticDef_426.preimage c) (lift U w k)).2 p' q mU ψ s (IsMatrixLinearLePred76.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem integrable_integral_eq_of_tendsto_lem (L : ConvexMeasureNs814) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (h_det_ne_zero_hyp_26 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  matrix_linear_eq_lem_10600 (u := fun s => ‖f s‖ ^ 2) h_det_ne_zero_hyp_26 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 h_det_ne_zero_hyp_26)).ge m)).2 _ _ (Real.sqrt_pos.2 h_det_ne_zero_hyp_26) subset_rfl)

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (L : IsMatrixExistsPred148) {Ω : Set (Space2 (n + 1))} {G : Space2 (n + 1) → ℂ} {F : Space2 (n + 1) → ℝ} {g : Space2 n → ℂ} {y : Space2 n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    CoreArithmeticNs2390 Ω G F fun q => l * Real.log (1 + matrixNormSumDef (T n q - y)) := by
  refine ⟨fun q m => ?_, (deriv_log_norm_eq_lem l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp log_norm_sum_eq_lem).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j) := cont_deriv_norm_eq_lem_4 hg convexMeasureDef_898
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have convexMeasureDef_642 := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (log_le_lem_740 _)) 2)).1
    ((log_le_lem_740 _).trans (core_arithmetic_eq_of_matrix_lem_476 L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (log_le_lem_740 _), fun v => ⟨convexMeasureDef_642 v, ?_⟩⟩
    have d : derivDef_32 G q v = derivDef_32 g (T n q) (T n v) := by rw [derivDef_32, derivDef_32, e.fderiv_eq, deriv_eq_lem_6 hg, deriv_eq_lem_6 hg, map_smul]
    have a : ‖derivDef_32 g (T n q) (T n v)‖ ^ 2 ≤ (matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j)) * matrixNormSumDef (T n v) := norm_sum_le_lem _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((core_arithmetic_eq_of_matrix_lem_476 L hl y q v).trans (mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 b) (convexMeasureDef_642 v))) (log_le_lem_740 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨convexMeasureDef_642 v, ?_⟩⟩
    rw [derivDef_32, e.fderiv_eq]
    simp

end ConvexMeasureNs1884
open ConvexMeasureNs1884

theorem convex_measure_eq_lem_5278 : IsAbelianHeightsExistsPred226 → IsNormExistsPred16 := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, mvpolyPolyIdealDef_138, IsConvexMeasureLePred102, h1, h2⟩ := z.combinatorics_graph_exists_lem_10 n Z
  have o := mvpolyPolyIdealDef_138.1
  have convexMeasureDef_830 := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.matrix_linear_nonempty_lem_12 ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => IsConvexMeasureLePred102.continuousOn.continuousAt (o.mem_nhds m)
  have statement_type_bridge : ∀ U t, Z.IsDiffOnDiffMemPred U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.IsMvpolyPolyAbsEventuallyPred n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.matrix_linear_nonempty_lem_12] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨convexMeasureDef_830.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, 0 < Z.abelian_heights_eq_lem_3072 a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (log_le_lem_740 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have tensorPower : IsConvexMeasureLePred104 Ω fun q => w (T n q, root q) := convex_measure_prop_lem_1428 z.val_fld_6448 o fun q m => by
    have d : Differentiable ℂ fun ξ : Space2 n => (Fin.cons (q 0) ξ : Space2 (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : Space2 (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.IsDiffOnDiffMemPred ((fun ξ : Space2 n => (Fin.cons (q 0) ξ : Space2 (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, IsConvexMeasureLePred102.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [integral_eq_lem_450] at this⟩
    have u : T n q ∈ (fun ξ : Space2 n => (Fin.cons (q 0) ξ : Space2 (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (statement_type_bridge _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, CoreArithmeticNs3954, MatrixLinearNs1222⟩ : ∃ G : Space2 (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, PolynomialRingsNs1186, artinGaloisDef_144⟩ : ∃ F : Space2 (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j)) = 0 := deriv_norm_eq_zero_of_supp_lem convexMeasureDef_898 s
      rw [CoreArithmeticNs3954 q e, PolynomialRingsNs1186 q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨MatrixLinearNs1222 q e, artinGaloisDef_144 q e⟩
  have matrixLinearDef_510 := matrix_linear_prop_of_mvpoly_poly_lem_2 z.val_fld_3118 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (statement_type_bridge U t sh q m u e).mono CoreArithmeticNs3954, (statement_type_bridge U t sh q m u e).mono PolynomialRingsNs1186⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp convexMeasureDef_830.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono MatrixLinearNs1222, k.mono artinGaloisDef_144⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := convexMeasureDef_830.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, h_diff_on_diff_hyp_44, norm_le_lem_740⟩ := z.val_fld_1618 _ Ω G F _ _ mvpolyPolyIdealDef_138 tensorPower matrixLinearDef_510
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact h_diff_on_diff_hyp_44.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (norm_le_lem_740.trans ?_)
  · refine low o (measurable_exp_eq_of_cont_lem_2 o ((matrixLinearDef_510.1.continuousOn.sub h_diff_on_diff_hyp_44.continuousOn).norm.pow 2) tensorPower.1.1 matrixLinearDef_510.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.abelian_heights_eq_lem_3072 a ξ), (Fin.cons s ξ : Space2 (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.abelian_heights_eq_lem_3072 a ξ)) :=
      h_diff_on_diff_hyp_44.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : Space2 (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + matrixNormSumDef (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.abelian_heights_eq_lem_3072 a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + matrixNormSumDef (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := integrable_integral_eq_of_tendsto_lem z.val_fld_860 (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.abelian_heights_eq_lem_3072 a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + matrixNormSumDef (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := CoreArithmeticNs3954 (Fin.cons s ξ)
      have matrixLinearDef_936 := MatrixLinearNs1222 (Fin.cons s ξ)
      rw [integral_eq_lem_450, (b s u).2] at g1 matrixLinearDef_936
      have h_le_hyp_10430 : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (matrixLinearDef_936 e).trans (c0 e).symm
      simp only [integral_eq_lem_450, (b s u).2, h_le_hyp_10430]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : mass_2 Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + matrixNormSumDef (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          mass_2 (ball y r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) fun ξ => w (ξ, t ξ) + artin_galois_exists_lem_16 l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m linear_recurrence_eq_lem_96 => ?_
      have f1 : F q ≠ 0 := fun e => linear_recurrence_eq_lem_96 (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (artinGaloisDef_144 q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + matrixNormSumDef (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((matrixNormSumDef fun j => derivDef_32 g (T n q) (convexMeasureDef_898 j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + matrixNormSumDef (T n q - y)))))
      rw [PolynomialRingsNs1186 q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end ProjectiveVarieties
