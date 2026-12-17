import Proofs.Matrix.MatrixFinrankRingHom
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixIff2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix69
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology Asymptotics Metric
open aux_sym_7836 (aux_sym_83)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902 (aux_decl_357 aux_lem_30736 aux_lem_4726 aux_sym_6933 aux_sym_6724)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230)
open aux_sym_7103.P (aux_lem_10752 aux_eq_lem_6319 aux_lem_5968 of_complex_lem_817 aux_lem_15327)
open aux_sym_9078 (aux_sym_5591)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem aux_decl_764 {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def AuxNs4571 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem AuxNs4571.mul (h : AuxNs4571 φ v m) (c : ContinuousAt ψ v) : AuxNs4571 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem AuxNs4571.aux_decl_448 (h : AuxNs4571 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : AuxNs4571 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem AuxNs4571.aux_lem_478 (h : AuxNs4571 φ v (m + 1)) : AuxNs4571 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem complex_deriv_le_of_analytic_lem (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, aux_sym_6612, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, aux_sym_6612, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem complex_deriv_iff_of_analytic_lem (a : AnalyticAt ℂ φ v) :
    AuxNs4571 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, AuxNs4571 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, aux_sym_6612, C0, b⟩ := complex_deriv_le_of_analytic_lem a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos aux_sym_6612)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have aux_sym_9724 := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self aux_sym_9724)).2 _
        (s w (mem_ball_self aux_sym_9724))))) aux_sym_9724).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (aux_decl_764 fun i => (h i).norm_left)
    obtain ⟨r, C, aux_sym_6612, C0, b⟩ := complex_deriv_le_of_analytic_lem a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v aux_sym_6612) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : AuxStruct54} (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {f : aux_sym_3583 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem aux_iff_lem_324 (h : v ∈ c.Ω) : aux_sym_83 D f (c.pt v) m ↔ AuxNs4571 (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.aux_sym_5420.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.aux_sym_5420.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  have d := ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (F.restrictScalars ℝ) _).comp (aux_sym_298.MvpolyMatrixNs34.analytic_lem hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.aux_sym_5420.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
theorem aux_lem_11841 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) : complexAnalyticDerivDef_15 := ⟨fun _ c _ _ h _ => aux_iff_lem_324 c hc ce h, fun _ _ _ _ => complex_deriv_iff_of_analytic_lem⟩

def aux_sym_7980 (f : aux_sym_3583 D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ}
theorem continuous_of_complex_analytic_lem_2 (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => aux_sym_7980 c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem det_eq_lem_19 (h : v ∈ c.Ω) : aux_decl_357 c G (c.pt v) = (of fun i => aux_sym_7980 c (G i) v).det := by
  rw [aux_decl_357, (c.bij.1 v h).2]; rfl
theorem aux_eq_lem_3900 (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    aux_decl_357 c (Function.update G a f) (c.pt v) = (of fun i => aux_sym_7980 c (G i) v)ᵀ.cramer (aux_sym_7980 c f v) a := by
  rw [det_eq_lem_19 h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (aux_sym_7980 c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem aux_lem_15128 (o : AuxNs4571 (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    AuxNs4571 (fun w => aux_decl_357 c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => aux_sym_7980 c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuous_of_complex_analytic_lem_2 (b i) j)
  exact (aux_decl_764 fun j => AuxNs4571.mul (φ := fun w => aux_sym_7980 c f w j) (Fin.cases o.aux_lem_478 ((complex_deriv_iff_of_analytic_lem a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((aux_eq_lem_3900 q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem aux_lem_9135 (z : f (c.pt v) = 0) (n : aux_decl_357 c G (c.pt v) ≠ 0) (o : ∀ i, AuxNs4571 (fun w => aux_decl_357 c (Function.update G i f) (c.pt w)) v m) :
    AuxNs4571 (fun w => f (c.pt w)) v (m + 1) := (complex_deriv_iff_of_analytic_lem a).2 ⟨z, fun p => AuxNs4571.aux_decl_448 (ψ := fun w => (of fun i => aux_sym_7980 c (G i) w)ᵀ.det)
  ((aux_decl_764 fun i => (o i).mul (continuous_of_complex_analytic_lem_2 (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (aux_sym_7980 c (G i) w p.succ * ·) (aux_eq_lem_3900 q i)).trans
      (congrFun (mulVec_cramer (of fun i => aux_sym_7980 c (G i) w)ᵀ (aux_sym_7980 c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuous_of_complex_analytic_lem_2 (b i) j))
  (((det_transpose _).trans (det_eq_lem_19 h).symm).trans_ne n)⟩

omit h a b in
theorem aux_sym_2141 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (wo : aux_sym_298.complexDef_385) (wz : aux_sym_2902.auxDef_628)
    (aux_sym_8253 : aux_sym_2902.complexDef_375) : aux_sym_8139 := by
  intro D C σ y y' u N m w ι F F' p d aux_sym_2634 mk
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have aux_sym_6746 : ∀ i, D.AuxStruct153 N k fun x => C.θ 3 x i := fun i => ⟨B.aux_sym_5811 i, fun γ g => (of_complex_lem_817 wt i).2 γ (aux_sym_2902.aux_sym_10111 d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun aux_sym_4243 _ _ i _ => (aux_iff_lem_324 c hc ce h').2 ((((aux_sym_5811 _).1 (aux_sym_4243 i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro aux_sym_4243 ne par i o
    let G : (ι → aux_sym_3583 D.n ℝ → ℂ) → ι × Fin (C.r 3) → aux_sym_3583 D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have aux_sym_4045 : ∀ q, D.AuxStruct153 N (w + k) (G F q) ∧ D.AuxStruct153 N (w + k) (G F' q) := fun q =>
      ⟨Z.AuxNs34.aux_lem_6664 (aux_sym_4243 _).1 (aux_sym_6746 _), Z.AuxNs34.aux_lem_6664 (aux_sym_4243 _).2 (aux_sym_6746 _)⟩
    have nz : ∀ F : ι → aux_sym_3583 D.n ℝ → ℂ, (∀ i, D.AuxStruct153 N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, aux_decl_357 c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (aux_eq_lem_6319 c hc ce cn hx (a j).1.1 fun l => (B.aux_sym_5811 (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.aux_sym_2561 σ u N x x' → aux_sym_5591 (fun J => σ (aux_decl_357 c (G F ∘ J) x)) fun J => aux_decl_357 c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (aux_sym_4243 i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (aux_sym_4243 i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := aux_lem_15327 (aux_sym_8253 D C c σ x x' u' N _ _ _ _ p d q aux_sym_4045 fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, aux_lem_30736 b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, aux_sym_6933⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, aux_sym_5952⟩ := nz F' (fun i => (aux_sym_4243 i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, aux_sym_1545⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (aux_sym_5811 _).1 (B.aux_sym_5811 l).1
    rw [aux_iff_lem_324 c hc ce h] at o
    refine (aux_iff_lem_324 c hc ce h').2 (AuxNs4571.aux_decl_448 (((aux_lem_9135 (f := G F' (i, l)) (G := G F' ∘ J) h' ((aux_sym_5811 _).1 (aux_sym_4045 _).2.1.1 _ h')
      (fun _ => (aux_sym_5811 _).1 (aux_sym_4045 _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) aux_sym_5952 fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt aux_sym_1545)
    rw [← Function.comp_update, ← aux_iff_lem_324 c hc ce h']
    refine ih _ _ (fun J => aux_decl_357 c (G F ∘ J)) (fun J => aux_decl_357 c (G F' ∘ J)) (fun J => ⟨aux_lem_5968 c wo fun _ => (aux_sym_4045 _).1,
      aux_lem_5968 c wo fun _ => (aux_sym_4045 _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (aux_sym_4243 i).1) x hx)) gp _ ?_
    beta_reduce
    rw [aux_iff_lem_324 c hc ce h, Function.comp_update]
    exact aux_lem_15128 (G := G F ∘ J) h ((aux_sym_5811 _).1 (aux_sym_4045 _).1.1.1 _ h) (fun _ => (aux_sym_5811 _).1 (aux_sym_4045 _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end aux_sym_6671.aux_sym_6966.Q
