import Proofs.Matrix.MatrixDetComplexLe18
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.aux_sym_3719 aux_sym_6671.aux_sym_298.MatrixDetNs28
open aux_sym_298 (AuxStruct68)
open aux_sym_10665 (aux_sym_9538 aux_sym_4547)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4 aux_sym_2164 aux_eq_lem_10492)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 norm_exp_eq_of_complex_lem_8)
open aux_sym_9078 (ex)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℂ} {M k : ℕ}

theorem aux_decl_427 : Lie.aux_sym_8163 := L.aux_lem_25823
theorem aux_sym_119 : Lie.AuxNs2224 := L.aux_lem_31058
theorem aux_sym_6249 : aux_sym_4547 := aux_sym_10665.Y.aux_sym_6249 aux_sym_78 aux_sym_1524 aux_sym_6407 aux_decl_458
theorem aux_lem_25126 (A : aux_sym_5046 D.n ℂ) {Y : ℝ → aux_sym_3583 D.n ℂ} {Y' : aux_sym_3583 D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem eq_zero_of_complex_deriv_lem_11 {Y W : ℝ → aux_sym_3583 D.n ℂ} {Y' W' u : aux_sym_3583 D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = aux_sym_135 y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (aux_sym_135 y) *ᵥ u = I • u) : aux_decl_12 D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (aux_lem_25126 _ b)
  have k := congrArg (aux_decl_12 D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have aux_sym_6612 := r.self_of_nhds
  rw [z] at aux_sym_6612 k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := aux_sym_6643 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_8728 (aux_mem_lem_2691 hy)) (shift aux_sym_6612) e
  rw [aux_eq_lem_10312 Y'] at k
  simp only [map_add, map_neg, map_smul, complex_eq_lem_383, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + aux_decl_12 D u W' * I_mul_I
theorem det_eq_zero_of_complex_lem {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (aux_decl_357 x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : AuxStruct68 D)
def aux_sym_5425 (f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ :=
  (aux_decl_357 (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem complex_deriv_lem_95 {f : aux_sym_3583 D.n ℝ → ℂ} (h : D.aux_sym_8435 f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((aux_sym_10665.P.aux_sym_8271 c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : AuxNs120 D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ complexDef_122 D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem aux_sym_7020 : D.aux_sym_9256 g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.aux_sym_905 (c.pt (φ v)) *ᵥ u = I • u →
      aux_decl_12 D u (aux_sym_135 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = aux_decl_12 D u (g *ᵥ aux_sym_135 (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => aux_sym_135 (c.pt (v + t • w))) (aux_sym_135 (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (linearMapComplexDef_12 D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => aux_sym_135 (c.pt (φ (v + t • w)))) (aux_sym_135 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (linearMapComplexDef_12 D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine eq_zero_of_complex_deriv_lem_11 y (y.fun_sub (aux_lem_25126 g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := eq_of_complex_lem_411 (aux_mem_lem_2691 q.2.1) (aux_sym_135 (c.pt (φ (v + s • w))) - g *ᵥ aux_sym_135 (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have aux_sym_7858 : ∀ η w, D.aux_sym_905 D.y₀ *ᵥ η = I • η →
      aux_decl_12 D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = aux_decl_12 D η (c.B *ᵥ w) := fun η w e => by
    have f := aux_sym_288 c aux_decl_427 aux_sym_119 h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (aux_sym_10665.P.aux_sym_192 (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, aux_eq_lem_10497 f] at f1
    have f2 := eq_of_complex_lem_411 (aux_mem_lem_2691 t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := aux_sym_352 c aux_decl_427 aux_sym_119 m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := aux_sym_6643 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400
      (aux_sym_8728 D.mem) (shift (aux_sym_1307 c v)) (aux_sym_1307 c w)
    have z' : ∀ x, aux_decl_12 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_eq_lem_383, z, map_zero]
    rw [e2 _ _ f2, complex_eq_lem_137, aux_eq_lem_10492 a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((aux_sym_352 c aux_decl_427 aux_sym_119 h f w).symm.trans p)]
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := aux_decl_369 c aux_decl_427 aux_sym_119 x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.aux_sym_68 D.y₀ * g * D.e2 (c.B *ᵥ v) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀))ᵀ * aux_sym_9261 D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = aux_sym_9261 D.L ℂ := aux_lem_10768 fun u x => by
    have b : ∀ s w, aux_decl_12 D (D.aux_sym_68 D.y₀ *ᵥ s) (c.B *ᵥ w) = aux_decl_12 D s (c.B *ᵥ w) := fun s w => by
      rw [← eq_of_complex_lem_231, eq_of_complex_lem_754 (aux_sym_1307 c w)]
    have a := aux_sym_7858 _ (R *ᵥ x) (eq_of_complex_lem_411 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← complex_eq_lem_137, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = aux_decl_12 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, eq_of_complex_lem_231, aux_eq_lem_10497 (eq_of_complex_lem_411 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [AuxStruct54.aux_sym_9256, aux_lem_31147 c h]
  exact mul_right_cancel₀ (det_ne_zero_lem_7 D.mem) (this.trans (one_mul _).symm)
theorem det_eq_of_complex_deriv_lem {f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ} (hf : ∀ i, D.aux_sym_8435 (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.aux_sym_9256 g (c.pt x) ^ k * H i x) :
    aux_sym_5425 c f (c.pt (φ v)) = D.aux_sym_9256 g (c.pt v) ^ ((c.N + 1) * k + 1) * (aux_decl_357 (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := det_lem_17 (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.aux_sym_9256 g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (complex_deriv_lem_95 c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((complex_deriv_lem_95 c (aux_sym_10665.P.mem_of_complex_lem_2 aux_decl_458 g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [aux_sym_5425, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, aux_sym_7020 c h a d t, mul_one]
end
theorem aux_decl_104 (a : D.AuxNs3719) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ complexDef_122 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, AuxNs120 D (D.e2 (c.B *ᵥ v)) := fun v => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ aux_mem_lem_1004).2.1 _ (eq_of_complex_lem_754 (aux_sym_1307 c v)))
  refine ⟨fun p => F (D.co D.y₀ (aux_sym_489 D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := aux_sym_9156 (c.bij.1 _ m).1 (a := a) (aux_le_lem_8275 j) p.1 z
  have t' := (aux_lem_12298 aux_sym_1524 aux_mem_lem_1004 (a0 p.2) (aux_lem_31147 c m ▸ (((aux_sym_78 D).1 _ aux_mem_lem_1004).2 _ (c.bij.1 _ m).1).2.1) (aux_lem_22736 _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (aux_sym_8472 aux_sym_1524 aux_sym_6407 aux_mem_lem_1004
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (aux_sym_5904.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (aux_lem_6033 _ _ _ i l) analyticAt_fst)
      (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => aux_sym_2164 (aux_lem_22736 _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [aux_lem_30529 aux_sym_1524 aux_mem_lem_1004 (aux_sym_2164 (aux_lem_22736 _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem complex_deriv_ne_zero_of_analytic_lem {a : D.AuxNs3719} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ complexDef_122 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = aux_sym_3392 (u • aux_sym_3459 (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← aux_eq_lem_2294, ← aux_lem_30529 aux_sym_1524 hx (aux_lem_22736 _ _ _) (aux_lem_1224 a _ hx u), aux_lem_30529 aux_sym_1524 hx (aux_lem_22736 _ _ _) (hφ (u, v) le_rfl h).2.2]
  have aux_sym_6612 : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, aux_eq_lem_4001]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨aux_sym_6612, n', fun e => aux_sym_6096 a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 aux_sym_6612.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, aux_eq_lem_4001, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem det_complex_of_analytic_lem {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (aux_decl_357 (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (aux_decl_357 (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem aux_sym_1945 (M0 : 0 < M) {f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ} (hf : ∀ i, D.AuxStruct153 M k (f i)) : aux_sym_9538 D ((c.N + 1) * k + 1) (aux_sym_5425 c f) := by
  intro a x hx j y hy
  obtain ⟨η, aux_sym_5940, O, h_step_54488, o', -, H⟩ := aux_sym_6249 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := aux_decl_104 c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have aux_sym_4387 : B v ∈ O := o' ⟨_, rfl, (aux_lem_31147 c h).trans (hB v).symm⟩
  have h_step_47800 : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (h_step_54488.eventually_mem aux_sym_4387))
  have aux_sym_2891 : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, aux_sym_5940]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → complexDef_122 D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.aux_sym_9256 (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [aux_lem_22086] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [aux_lem_31147 c m.1, ← hB]; exact m.2) _ y (aux_sym_2891 ζ z) t, aux_lem_31147 c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_exp_eq_of_complex_lem_8 M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have aux_sym_7933 := lq 0
  simp only [ofReal_zero, add_zero] at aux_sym_7933
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, aux_sym_4387⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (aux_decl_357 (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨aux_sym_6612, n', n0, n⟩ := complex_deriv_ne_zero_of_analytic_lem c h hφ
    have μ := ((complex_analytic_lem_42 a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [aux_sym_6612] at n1
    refine det_eq_zero_of_complex_lem n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n aux_sym_6612.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually h_step_47800).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (aux_sym_7933.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, aux_sym_4387⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have aux_sym_9222 := (aux_lem_12298 aux_sym_1524 hx (aux_lem_22736 _ _ _) t1 (aux_lem_22736 _ _ _)).1 t2
    rw [← aux_eq_lem_12250] at aux_sym_9222
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, aux_sym_4387⟩ _ _ (by simpa using t0) aux_sym_9222)
    rw [aux_eq_lem_12250, aux_lem_32942 hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (aux_ne_zero_lem_550 t1.1 t2)) e
  refine (det_complex_of_analytic_lem _ (fun i => a1 i _ ⟨m0, aux_sym_4387⟩) (aux_sym_7933.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := det_eq_of_complex_deriv_lem c h (aux_lem_22736 a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (h_step_47800.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ aux_sym_10665.Y.aux_lem_6415 M0 (aux_sym_2891 _ (it t t0))))
    fun i => h_step_47800.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← aux_lem_30529 aux_sym_1524 hx (aux_sym_10665.Y.of_complex_lem_42 aux_sym_1524 a _) (hy t t0), ← aux_lem_22086, aux_lem_30529 aux_sym_1524 hx (aux_lem_22736 _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_ne_zero_lem_550 hx t1.2.2))]

end aux_sym_6671.aux_sym_10278.H
