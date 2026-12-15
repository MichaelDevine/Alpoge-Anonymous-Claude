import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs696
namespace CoreArithmeticNs626
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : MatrixLinearNs696 S} {u : Completion S}
def CoreArithmeticNs3170 (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem CoreArithmeticNs3170.add (a : CoreArithmeticNs3170 J X) (b : CoreArithmeticNs3170 J Y) : CoreArithmeticNs3170 J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem CoreArithmeticNs3170.smul (a : CoreArithmeticNs3170 J X) (c : ℂ) : CoreArithmeticNs3170 J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_216 (a : CoreArithmeticNs3170 J X) (e : ∀ u, X u = Y u) : CoreArithmeticNs3170 J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : MatrixLinearNs696 S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∀ b ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, CoreArithmeticNs3170 J (matrix_linear_eq_lem_166 a * X * matrix_linear_eq_lem_166 b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.mvpoly_poly_eq_lem_14 (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.core_arithmetic_prop_lem_12 (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.mvpoly_poly_eq_lem_14
theorem G.core_arithmetic_mem_lem_6 (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.mvpoly_poly_exists_of_ideal_prime_lem) : G P J (matrix_linear_eq_lem_166 c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).core_arithmetic_eq_lem_216 fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.mvpoly_poly_exists_of_ideal_prime_lem) : G P J (X * matrix_linear_eq_lem_166 c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).core_arithmetic_eq_lem_216 fun _ => rfl
theorem G.IsMatrixLinearPropPred (p : G P J X) : CoreArithmeticNs3170 J X := (p 1 (one_mem _) 1 (one_mem _)).core_arithmetic_eq_lem_216 fun _ => rfl
theorem core_arithmetic_lt_lem_330 (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem det_sum_exists_lem (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (matrix_eq_zero_lem_168 : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have h_ne_hyp_80 : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← matrix_eq_zero_lem_168 (c w), ← matrix_eq_zero_lem_168 w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [h_ne_hyp_80, h_ne_hyp_80]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem tac_step_4 (A : P.SchemesCurvesNs918) (M : P.NormStruct42 J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (artin_galois_lt_lem_100 : ∀ u, P.σ (P.σ u) = u) (h_mem_hyp_2170 : P.σ ∈ P.mvpoly_poly_exists_of_ideal_prime_lem) (adj : ∀ y ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, ∃ y' ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, MatrixLinearNs42 (matrix_linear_eq_lem_166 y) (matrix_linear_eq_lem_166 y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', matrix_linear_eq_lem_2192⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨ArtinGaloisNs674, h2⟩ := M.norm_exists_fld
  obtain ⟨MatrixLinearNs1582, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem h_mem_hyp_2170 ha') h_mem_hyp_2170)
  have h_step_hyp_52674 : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, artin_galois_lt_lem_100]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |ArtinGaloisNs674| * ‖b‖) + |MatrixLinearNs1582| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨PolynomialRingsNs1868, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |PolynomialRingsNs1868| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |PolynomialRingsNs1868| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (core_arithmetic_lt_lem_330 _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := det_sum_exists_lem P.σ (P.σ * a' * P.σ) a (J k) P.d MatrixLinearNs1582 h_step_hyp_52674 (fun w z => (hσ w _).symm.trans ((matrix_linear_eq_lem_2192.symm _ _).symm.trans (h_step_hyp_52674 _ _).symm)) (M.symm k) A.prop_fld_1966 (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |ArtinGaloisNs674| * ‖b‖ * ‖u‖) + |MatrixLinearNs1582| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (core_arithmetic_lt_lem_330 _ _ _)))) (norm_nonneg _))) (h5.trans (core_arithmetic_lt_lem_330 _ _ _))))
      _ = _ := by ring
theorem tendsto_norm_exists_lem (M : P.NormStruct42 J) (mvpoly_poly_det_exists_lem_2 : MatrixLinearNs42 P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, h_step_hyp_48746, h_step_hyp_21206⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ h_step_hyp_48746).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← mvpoly_poly_det_exists_lem_2.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem core_arithmetic_eq_of_tendsto_lem {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : MatrixLinearNs42 X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : ConvexMeasureNs724 X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem core_arithmetic_eq_lem_14088 (p : ConvexMeasureNs724 X u) (q : ConvexMeasureNs724 Y u) : ConvexMeasureNs724 (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem core_arithmetic_eq_lem_5204 {X' Y' : Module.End ℂ S} (p : MatrixLinearNs42 X X') (q : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem core_arithmetic_eq_lem_6146 (p : MatrixLinearNs42 X Y) : MatrixLinearNs42 (X + Y) (X + Y) := by
  have := core_arithmetic_eq_lem_5204 p p.symm
  rwa [add_comm Y X] at this
theorem tendsto_abs_eq_lem_10 {y y' : S →L[ℂ] S} (h : MatrixLinearNs42 (matrix_linear_eq_lem_166 y') (matrix_linear_eq_lem_166 y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem core_arithmetic_prop_of_tendsto_lem_2 {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : MatrixLinearNs42 X Y) (hy : MatrixLinearNs42 (matrix_linear_eq_lem_166 y') (matrix_linear_eq_lem_166 y))
    (e : matrix_linear_eq_lem_166 y * X - X * matrix_linear_eq_lem_166 y = c • Z) (e' : matrix_linear_eq_lem_166 y' * X - X * matrix_linear_eq_lem_166 y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (matrix_linear_mem_lem_432 : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (mvpolyPolyIdealDef_20 : ConvexMeasureNs724 X u) (h_step_hyp_54236 : ConvexMeasureNs724 Z' u) : ConvexMeasureNs724 (X + Y) (y.completion u) := by
  refine core_arithmetic_eq_lem_14088 (fun v => ?_) (core_arithmetic_eq_of_tendsto_lem (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [tendsto_abs_eq_lem_10 hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, mvpolyPolyIdealDef_20, h_step_hyp_54236, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (matrix_linear_mem_lem_432.const_smul c)
theorem matrix_det_eq_zero_lem_2 (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem mvpoly_poly_deriv_exists_lem_52 (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem abs_eq_lem_898 (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end CoreArithmeticNs626
open CoreArithmeticNs626
theorem core_arithmetic_eq_lem_21862 : IsMatrixLinearMemPred6 → TendstoNormStruct → IsMatrixLinearIffPred2 := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨matrixLinearDef_800, core_arithmetic_exists_lem_920, h_eq_hyp_3374, hσ, artin_galois_lt_lem_100, h_mem_hyp_2170, -, -, CoreArithmeticNs1070, -, -, -, MatrixLinearNs380, h_step_hyp_6068, -, adj, nm⟩ := K S P A
  have h_step_hyp_26836 : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun artin_galois_lt_lem_100 u
  have g := tac_step_4 A M hσ h_step_hyp_26836 h_mem_hyp_2170 adj
  have core_arithmetic_mem_lem_184 : P.N ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (by simp)
  have gc : G P J P.supp_coeff_eq_lem_16 := (g.core_arithmetic_mem_lem_6 core_arithmetic_mem_lem_184).core_arithmetic_prop_lem_12 (g.r core_arithmetic_mem_lem_184)
  have g1 : G P J P.derivDef_8 := (g.add gc).smul _
  have g2 : G P J P.IsPolynomialRingsExistsPred102 := (g.core_arithmetic_prop_lem_12 gc).smul _
  have coreArithmeticDef_2204 : G P J P.matrixLinearDef_1004 := ((g2.core_arithmetic_mem_lem_6 h_mem_hyp_2170).r h_mem_hyp_2170).mvpoly_poly_eq_lem_14
  have artin_galois_eq_lem_10278 : G P J P.matrixLinearDef_476 := ((g1.core_arithmetic_mem_lem_6 h_mem_hyp_2170).r h_mem_hyp_2170).mvpoly_poly_eq_lem_14
  have artin_galois_eq_lem_1364 : G P J P.d' := ((g.core_arithmetic_mem_lem_6 h_mem_hyp_2170).r h_mem_hyp_2170).mvpoly_poly_eq_lem_14
  have mvpoly_poly_det_exists_lem_2 : MatrixLinearNs42 P.d P.d' := by rw [h_eq_hyp_3374]; exact (congrArg (MatrixLinearNs42 · _) core_arithmetic_exists_lem_920).mpr (core_arithmetic_eq_lem_5204 matrixLinearDef_800.val_fld_26 matrixLinearDef_800.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, MatrixLinearNs42 X Y → G P J X → G P J Y → (∀ v, ‖(P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) v‖ ≤ ‖(X + Y) v‖) → ∀ u, ConvexMeasureNs724 (X + Y) u → P.IsTendstoExistsPred u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (core_arithmetic_eq_lem_6146 a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (h_step_hyp_26836 v)).symm.trans (M.symm k u (P.σ v))) M.bdd (tendsto_norm_exists_lem M mvpoly_poly_det_exists_lem_2)
      (p.add q).IsMatrixLinearPropPred.1 (p.add q).IsMatrixLinearPropPred.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z IsConvexMeasureExistsPred82 => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, polynomial_rings_not_lem_24, -, convexMeasureDef_106⟩ := nm (s j)
    rw [convexMeasureDef_106] at polynomial_rings_not_lem_24
    simp only [List.mem_cons, List.not_mem_nil, or_false] at IsConvexMeasureExistsPred82
    rcases IsConvexMeasureExistsPred82 with rfl | rfl | rfl | rfl
    · exact le (polynomial_rings_not_lem_24.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (polynomial_rings_not_lem_24.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.IsTendstoExistsPred u → ConvexMeasureNs724 P.derivDef_8 u ∧ ConvexMeasureNs724 P.IsPolynomialRingsExistsPred102 u ∧ ConvexMeasureNs724 P.matrixLinearDef_1004 u ∧ ConvexMeasureNs724 P.matrixLinearDef_476 u := fun u ⟨s, hs, t⟩ =>
    ⟨core_arithmetic_eq_of_tendsto_lem hs matrixLinearDef_800.val_fld_26 (t _ (by simp)), core_arithmetic_eq_of_tendsto_lem hs matrixLinearDef_800.adj (t _ (by simp)), core_arithmetic_eq_of_tendsto_lem hs matrixLinearDef_800.val_fld_26.symm (t _ (by simp)), core_arithmetic_eq_of_tendsto_lem hs matrixLinearDef_800.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ mvpoly_poly_det_exists_lem_2 g artin_galois_eq_lem_1364 fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.IsPolynomialRingsExistsPred102 + P.matrixLinearDef_476) v‖])
  have s2 := st _ _ matrixLinearDef_800.adj g2 artin_galois_eq_lem_10278 fun v => le_rfl
  have witt_subspace_eq_lem_2272 := st _ _ matrixLinearDef_800.val_fld_26 g1 coreArithmeticDef_2204 fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.ConvexMeasureNs1628 ↔ P.IsTendstoExistsPred u := fun u => ⟨fun h => s1 u (core_arithmetic_eq_lem_14088 h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (ConvexMeasureNs724 · u) core_arithmetic_exists_lem_920).mpr (core_arithmetic_eq_lem_14088 a b), (congrArg (ConvexMeasureNs724 · u) h_eq_hyp_3374).mpr (core_arithmetic_eq_lem_14088 c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => core_arithmetic_eq_lem_14088 (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => core_arithmetic_eq_lem_14088 (four u h).1 (four u h).2.2.1, witt_subspace_eq_lem_2272 u⟩,
    fun h => core_arithmetic_eq_lem_14088 h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, core_arithmetic_eq_lem_17954, t⟩ := (hs u).1 hu
    have h_eq_hyp_7516 : matrix_linear_eq_lem_166 P.L * P.IsPolynomialRingsExistsPred102 - P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 P.L = (0 : ℂ) • P.IsPolynomialRingsExistsPred102 := by rw [zero_smul, MatrixLinearNs380.eq, sub_self]
    have tb := t P.IsPolynomialRingsExistsPred102 (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact core_arithmetic_prop_of_tendsto_lem_2 core_arithmetic_eq_lem_17954 matrixLinearDef_800.adj A.val_fld_1368 CoreArithmeticNs1070 CoreArithmeticNs1070 tb tb b b
    · exact core_arithmetic_prop_of_tendsto_lem_2 core_arithmetic_eq_lem_17954 matrixLinearDef_800.adj A.val_fld_524.symm h_eq_hyp_7516 h_step_hyp_6068 tb tb b c
    · exact core_arithmetic_prop_of_tendsto_lem_2 core_arithmetic_eq_lem_17954 matrixLinearDef_800.adj A.val_fld_524 h_step_hyp_6068 h_eq_hyp_7516 tb (t P.matrixLinearDef_1004 (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [abs_eq_lem_898]; exact P.ConvexMeasureNs1628.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [mvpoly_poly_deriv_exists_lem_52]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [matrix_det_eq_zero_lem_2]; exact p _ (q u hu)
end ProjectiveVarieties.CoreArithmeticNs3214
