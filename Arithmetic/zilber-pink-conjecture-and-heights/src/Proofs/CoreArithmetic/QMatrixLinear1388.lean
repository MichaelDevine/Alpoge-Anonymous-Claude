import Proofs.CoreArithmetic.MatrixLinearNs1772MatrixLinearNs1980
import Proofs.ArtinGalois.PArtinGaloisIff
import Proofs.ArtinGalois.ConvexMeasureSitesNsMatrixLinearNs332
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology Asymptotics Metric
open PolynomialRingsNs1684 (CoreArithmeticNs28)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem core_arithmetic_dvd_lem_168 matrix_eq_lem_450 artin_galois_eq_lem_6518 matrix_dvd_lem_12)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef)
open ArtinGaloisNs2080.P (det_card_eq_lem_6 matrix_det_card_eq_lem_2 polynomial_rings_ne_zero_lem_96 mvpoly_poly_eq_lem_2286 matrix_linear_exists_lem_692)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem matrix_linear_prop_lem_1388 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def CoreArithmeticNs2670 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem CoreArithmeticNs2670.mul (h : CoreArithmeticNs2670 φ v m) (c : ContinuousAt ψ v) : CoreArithmeticNs2670 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem CoreArithmeticNs2670.core_arithmetic_eq_lem_300 (h : CoreArithmeticNs2670 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : CoreArithmeticNs2670 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem CoreArithmeticNs2670.abs_eq_lem_28 (h : CoreArithmeticNs2670 φ v (m + 1)) : CoreArithmeticNs2670 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem diff_norm_le_lem (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, abelianHeightsDef_526, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, abelianHeightsDef_526, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem deriv_iff_lem_12 (a : AnalyticAt ℂ φ v) :
    CoreArithmeticNs2670 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, CoreArithmeticNs2670 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, abelianHeightsDef_526, C0, b⟩ := diff_norm_le_lem a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos abelianHeightsDef_526)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have IsCoreArithmeticExistsPred468 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self IsCoreArithmeticExistsPred468)).2 _
        (s w (mem_ball_self IsCoreArithmeticExistsPred468))))) IsCoreArithmeticExistsPred468).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (matrix_linear_prop_lem_1388 fun i => (h i).norm_left)
    obtain ⟨r, C, abelianHeightsDef_526, C0, b⟩ := diff_norm_le_lem a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v abelianHeightsDef_526) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem val_iff_of_tendsto_lem (h : v ∈ c.Ω) : CoreArithmeticNs28 D f (c.pt v) m ↔ CoreArithmeticNs2670 (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.matrix_linear_eq_lem_6810.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  have d := ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.matrix_linear_eq_lem_6810.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
theorem core_arithmetic_eq_lem_9146 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) : IsDerivNormIffPred := ⟨fun _ c _ _ h _ => val_iff_of_tendsto_lem c hc ce h, fun _ _ _ _ => deriv_iff_lem_12⟩

def IsDerivExistsPred14 (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem cont_det_deriv_mem_lem (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => IsDerivExistsPred14 c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem det_mem_lem_6 (h : v ∈ c.Ω) : deriv_dvd_lem c G (c.pt v) = (of fun i => IsDerivExistsPred14 c (G i) v).det := by
  rw [deriv_dvd_lem, (c.bij.1 v h).2]; rfl
theorem core_arithmetic_eq_lem_5904 (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    deriv_dvd_lem c (Function.update G a f) (c.pt v) = (of fun i => IsDerivExistsPred14 c (G i) v)ᵀ.cramer (IsDerivExistsPred14 c f v) a := by
  rw [det_mem_lem_6 h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (IsDerivExistsPred14 c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem core_arithmetic_eq_lem_11700 (o : CoreArithmeticNs2670 (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    CoreArithmeticNs2670 (fun w => deriv_dvd_lem c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => IsDerivExistsPred14 c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => cont_det_deriv_mem_lem (b i) j)
  exact (matrix_linear_prop_lem_1388 fun j => CoreArithmeticNs2670.mul (φ := fun w => IsDerivExistsPred14 c f w j) (Fin.cases o.abs_eq_lem_28 ((deriv_iff_lem_12 a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((core_arithmetic_eq_lem_5904 q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem core_arithmetic_eq_lem_7130 (z : f (c.pt v) = 0) (n : deriv_dvd_lem c G (c.pt v) ≠ 0) (o : ∀ i, CoreArithmeticNs2670 (fun w => deriv_dvd_lem c (Function.update G i f) (c.pt w)) v m) :
    CoreArithmeticNs2670 (fun w => f (c.pt w)) v (m + 1) := (deriv_iff_lem_12 a).2 ⟨z, fun p => CoreArithmeticNs2670.core_arithmetic_eq_lem_300 (ψ := fun w => (of fun i => IsDerivExistsPred14 c (G i) w)ᵀ.det)
  ((matrix_linear_prop_lem_1388 fun i => (o i).mul (cont_det_deriv_mem_lem (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (IsDerivExistsPred14 c (G i) w p.succ * ·) (core_arithmetic_eq_lem_5904 q i)).trans
      (congrFun (mulVec_cramer (of fun i => IsDerivExistsPred14 c (G i) w)ᵀ (IsDerivExistsPred14 c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => cont_det_deriv_mem_lem (b i) j))
  (((det_transpose _).trans (det_mem_lem_6 h).symm).trans_ne n)⟩

omit h a b in
theorem core_arithmetic_prop_lem_698 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20)
    (sum_eq_lem_1946 : MatrixLinearNs806.IsMatrixLinearLtPred46) : submoduleDef_258 := by
  intro D C σ y y' u N m w ι F F' p d matrix_linear_mem_lem_616 mk
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ i, D.ArtinGaloisNs1316 N k fun x => C.θ 3 x i := fun i => ⟨B.artin_galois_prop_lem_1672 i, fun γ g => (mvpoly_poly_eq_lem_2286 wt i).2 γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun polynomial_rings_iff_lem_218 _ _ i _ => (val_iff_of_tendsto_lem c hc ce h').2 ((((artin_galois_prop_lem_1672 _).1 (polynomial_rings_iff_lem_218 i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro polynomial_rings_iff_lem_218 ne par i o
    let G : (ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) → ι × Fin (C.r 3) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have convexMeasureDef_320 : ∀ q, D.ArtinGaloisNs1316 N (w + k) (G F q) ∧ D.ArtinGaloisNs1316 N (w + k) (G F' q) := fun q =>
      ⟨Z.ConvexMeasureSitesNs.witt_subspace_eq_lem_688 (polynomial_rings_iff_lem_218 _).1 (matrix_linear_eq_zero_of_norm_lem_2 _), Z.ConvexMeasureSitesNs.witt_subspace_eq_lem_688 (polynomial_rings_iff_lem_218 _).2 (matrix_linear_eq_zero_of_norm_lem_2 _)⟩
    have nz : ∀ F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ i, D.ArtinGaloisNs1316 N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, deriv_dvd_lem c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (matrix_det_card_eq_lem_2 c hc ce cn hx (a j).1.1 fun l => (B.artin_galois_prop_lem_1672 (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.IsMatrixLinearExistsPred124 σ u N x x' → ConvexMeasureNs1122 (fun J => σ (deriv_dvd_lem c (G F ∘ J) x)) fun J => deriv_dvd_lem c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (polynomial_rings_iff_lem_218 i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (polynomial_rings_iff_lem_218 i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := matrix_linear_exists_lem_692 (sum_eq_lem_1946 D C c σ x x' u' N _ _ _ _ p d q convexMeasureDef_320 fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, core_arithmetic_dvd_lem_168 b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl matrix_linear_mem_lem_616).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, artin_galois_eq_lem_6518⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := nz F' (fun i => (polynomial_rings_iff_lem_218 i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, matrixLinearDef_216⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (artin_galois_prop_lem_1672 _).1 (B.artin_galois_prop_lem_1672 l).1
    rw [val_iff_of_tendsto_lem c hc ce h] at o
    refine (val_iff_of_tendsto_lem c hc ce h').2 (CoreArithmeticNs2670.core_arithmetic_eq_lem_300 (((core_arithmetic_eq_lem_7130 (f := G F' (i, l)) (G := G F' ∘ J) h' ((artin_galois_prop_lem_1672 _).1 (convexMeasureDef_320 _).2.1.1 _ h')
      (fun _ => (artin_galois_prop_lem_1672 _).1 (convexMeasureDef_320 _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) matrix_eq_zero_lem_168 fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt matrixLinearDef_216)
    rw [← Function.comp_update, ← val_iff_of_tendsto_lem c hc ce h']
    refine ih _ _ (fun J => deriv_dvd_lem c (G F ∘ J)) (fun J => deriv_dvd_lem c (G F' ∘ J)) (fun J => ⟨polynomial_rings_ne_zero_lem_96 c wo fun _ => (convexMeasureDef_320 _).1,
      polynomial_rings_ne_zero_lem_96 c wo fun _ => (convexMeasureDef_320 _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (polynomial_rings_iff_lem_218 i).1) x hx)) gp _ ?_
    beta_reduce
    rw [val_iff_of_tendsto_lem c hc ce h, Function.comp_update]
    exact core_arithmetic_eq_lem_11700 (G := G F ∘ J) h ((artin_galois_prop_lem_1672 _).1 (convexMeasureDef_320 _).1.1.1 _ h) (fun _ => (artin_galois_prop_lem_1672 _).1 (convexMeasureDef_320 _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end PureShimura.MatrixLinearNs1772.Q
