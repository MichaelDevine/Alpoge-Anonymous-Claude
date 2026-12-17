import Proofs.Matrix.MatrixDetLinearMap17
import Proofs.LinearMap.LinearMapRingHomSubringEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2466
open Matrix Complex Filter Topology
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4 aux_sym_2164 aux_lem_273 aux_sym_5776)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_sym_7565 E aux_eq_lem_16433 aux_sym_8306)
open aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 (aux_sym_378)
variable {D : AuxStruct54} {x y y' : aux_sym_3583 D.n ℝ} {ξ η Z : aux_sym_3583 D.n ℂ} {G : aux_sym_5046 D.n ℂ} {f : aux_sym_6710 D} {k : ℕ} {φ : aux_sym_3583 D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem aux_sym_9805 (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem aux_decl_343 (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.MatrixDetNs5.eq_of_det_lem_39 u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.MatrixDetNs5.aux_eq_lem_3120 u (by rw [e2, e1, h]))⟩
theorem aux_eq_lem_8153 (h : aux_sym_8306 P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem complex_eq_lem_464 (y : aux_sym_3583 D.n ℝ) : (D.aux_sym_68 y)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * D.pm y := by
  have := congrArg transpose (N.MatrixDetNs5.complex_eq_lem_401 (aux_sym_135 y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.aux_eq_lem_13520] at this
  exact this.symm
theorem aux_decl_820 (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.aux_sym_68 y * (ad D.L ℂ Z * D.aux_sym_68 y) = ad D.L ℂ Z * D.aux_sym_68 y :=
  (aux_decl_343 (L.det_ne_zero_lem_7 D.mem) (complex_eq_lem_464 y) (complex_eq_lem_464 y) ((L.aux_eq_lem_351 Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.MatrixDetNs5.complex_eq_lem_651 (N.MatrixDetNs5.aux_sym_8728 hy) h))
theorem aux_sym_6266 (σ : ℂ →+* ℂ) (a : AuxNs120 D G) (m : aux_sym_8306 ((D.aux_sym_68 y).map σ) (D.aux_sym_68 y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (aux_sym_9261 D.L ℂ).map σ = aux_sym_9261 D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.aux_sym_68 y).map σ)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← complex_eq_lem_464, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : aux_sym_5046 D.n ℂ, AuxNs120 D g → g * g' = 1 → gᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.MatrixDetNs5.aux_eq_lem_10492 a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(aux_decl_343 (L.det_ne_zero_lem_7 D.mem) p (complex_eq_lem_464 y') (k _ _ a u)).1 m.a,
    (aux_decl_343 (L.det_ne_zero_lem_7 D.mem) (complex_eq_lem_464 y') p (k _ _ (aux_lem_273 a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem aux_sym_216 (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : AuxNs120 D G) (m : aux_sym_8306 ((D.aux_sym_68 y).map σ) (D.aux_sym_68 y') G) (Z : aux_sym_3583 D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.aux_sym_68 y * ad D.L ℂ Z).trace = (D.aux_sym_68 y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := aux_sym_6266 σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, aux_eq_lem_1058, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, aux_eq_lem_1058] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, aux_eq_lem_10227,
      aux_eq_lem_8153 m (by rw [← Matrix.map_mul, ← Matrix.map_mul, aux_decl_820 hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem aux_sym_10745 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def aux_sym_358 : aux_sym_3583 D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.aux_sym_68 D.y₀) ∘ₗ L.aux_sym_5248 D.L ℂ)
variable (K : AuxStruct76 D)
def aux_decl_274 : aux_sym_3583 D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem aux_eq_lem_8122 (z : ℂ × aux_sym_3583 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - aux_sym_358 D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), aux_decl_274 K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem eq_of_complex_lem_8 (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem eq_of_complex_lem_966 (Z : aux_sym_3583 D.n ℂ) : K.B *ᵥ aux_decl_274 K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.aux_sym_1303.2])
theorem eq_of_complex_lem_655 (v : Fin K.N → ℂ) : aux_decl_274 K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.aux_sym_1303.1, one_mulVec])
theorem aux_sym_9029 (h : D.pm D.y₀ *ᵥ Z = 0) : aux_decl_274 K Z = 0 := by rw [← eq_of_complex_lem_655 K (aux_decl_274 K Z), eq_of_complex_lem_966, h, map_zero]
theorem aux_sym_6568 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem aux_lem_3051 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.MatrixDetNs5.complex_eq_zero_lem_38 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) h)).trans (zero_mulVec _)
theorem complex_analytic_lem_74 (z : ℂ × aux_sym_3583 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    complex_analytic_iff_lem_4.1 ((aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 ((aux_sym_378 K.B.mulVecLin _).comp analyticAt_snd)).aux_sym_191).aux_sym_192 (aux_sym_9621.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((aux_sym_358 D).analyticAt _).comp b))).prod (((aux_decl_274 K).analyticAt _).comp b)
theorem eq_of_complex_lem_698 (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [aux_eq_lem_8122, aux_eq_lem_300 (aux_sym_6568 (eq_of_complex_lem_8 K _)) (eq_of_complex_lem_8 K _), eq_of_complex_lem_655, show aux_sym_358 D (K.B *ᵥ v) = 0 from
    (congrArg trace (complex_eq_zero_lem_3 (eq_of_complex_lem_8 K v))).trans (trace_zero _ _), sub_zero]
theorem complex_deriv_eq_lem_4 (z : ℂ × aux_sym_3583 D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    aux_sym_3308 K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (aux_decl_274 K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * aux_sym_358 D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, aux_eq_lem_8122,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem complex_deriv_lem_99 (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.aux_sym_6987 k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (aux_decl_274 K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * aux_sym_358 D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [AuxStruct76.aux_sym_6987, complex_deriv_eq_lem_4 K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem tendsto_nhds_lem_60 (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.aux_sym_5420.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem aux_sym_96.aux_sym_283 (h : aux_sym_96 φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(tendsto_nhds_lem_60 K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem complex_analytic_iff_lem (hy : y ∈ D.X) : complexEventuallyNhdsDef_25 D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, aux_decl_274 K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, eq_of_complex_lem_655]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (aux_sym_378 K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (aux_sym_96.aux_sym_283 K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((aux_decl_274 K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem complex_analytic_lem_29 (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((complex_analytic_iff_lem K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem of_complex_analytic_lem_10 (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : complexEventuallyNhdsDef_25 D f y :=
  (complex_analytic_iff_lem K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem nhds_of_complex_lem_9 (hy : y ∈ D.X) (h : complexEventuallyNhdsDef_25 D f y) (s : ℂ) (z : ℂ × aux_sym_3583 D.n ℂ) :
    aux_sym_3308 K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.aux_sym_6987 k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((complex_analytic_iff_lem K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [AuxStruct76.hat, Pi.add_apply, complex_deriv_lem_99 K m (e.symm ▸ a.differentiableAt), e]
  exact complex_deriv_eq_lem_4 K z q.1 a.differentiableAt
theorem aux_eq_lem_15190 : D.aux_sym_68 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.aux_sym_1303.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.aux_sym_1303.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [AuxStruct54.aux_sym_68, AuxStruct54.pm, N.MatrixDetNs5.aux_eq_lem_5369, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem det_eq_of_complex_lem_7 (G : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_9256 G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [AuxStruct54.aux_sym_9256, (aux_eq_lem_15190 K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (aux_eq_lem_15190 K).2, mul_one, add_sub_cancel]
theorem aux_mem_lem_2084 (aux_sym_5355 : aux_sym_298.auxDef_229) (h : f ∈ D.aux_sym_4913) : K.aux_sym_6987 k Z f ∈ D.aux_sym_4913 := by
  obtain ⟨𝓗, m, d, c, a⟩ := aux_sym_5355 D K.toAuxStruct68
  have cg : ∀ f f' : aux_sym_6710 D, f ∈ D.aux_sym_4913 → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.aux_sym_4913 := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : aux_sym_9621 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (aux_sym_9621.e2 (aux_sym_9621.aux_sym_191 (v := fun v => K.B *ᵥ v) fun i =>
    aux_sym_5776 (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).aux_sym_192 (aux_sym_9621.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (aux_sym_5776 (f := fun i v => aux_decl_274 K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => aux_sym_5776 (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (aux_sym_5776 b fun i => 𝓗.algebraMap_mem (aux_sym_358 D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [complex_deriv_lem_99 K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (aux_decl_274 K _), map_sum, congrArg (aux_sym_358 D) (aux_decl_33 _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (aux_sym_1524 : auxDef_11238)
include aux_sym_1524
theorem aux_sym_209 (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((aux_sym_1524 D).2.2 _ aux_sym_4150).2.1 _ h
theorem complex_deriv_eq_lem_52 (z : ℂ × aux_sym_3583 D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : aux_sym_3583 D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - aux_sym_358 D b) + p.1 * aux_sym_358 D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -aux_decl_274 K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.aux_eq_lem_5927, aux_lem_3051 (eq_of_complex_lem_8 K _) (eq_of_complex_lem_8 K _), L.aux_eq_zero_lem_1359]
  have t := aux_sym_9805 c (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)) (by rw [← L.aux_sym_5935, ← mulVec_add, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
    (by rw [← L.aux_sym_6328, ← mulVec_sub, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [AuxStruct54.e2, mulVec_add, mulVec_smul, L.aux_eq_lem_14178, L.aux_sym_5935, L.aux_sym_8511, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, aux_sym_10665.P.aux_sym_5116 c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.MatrixDetNs5.aux_decl_204 (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - aux_sym_358 D (b + s • (s • w - r))) - p.1 * aux_sym_358 D (s • w - r),
    aux_decl_274 K (s • w - r))) (complex_analytic_lem_74 K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [aux_eq_lem_8122, aux_eq_lem_8122, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem complex_eq_lem_614 (u z : ℂ × aux_sym_3583 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (aux_sym_1524 D).1 _ (aux_sym_209 aux_sym_1524 (aux_sym_6568 (eq_of_complex_lem_8 K p.2)))
  rw [VectorField.lieBracket, complex_deriv_eq_lem_52 K aux_sym_1524 z p _ rfl, complex_deriv_eq_lem_52 K aux_sym_1524 u p _ rfl, aux_eq_lem_8122, aux_eq_lem_8122, aux_eq_lem_8122, L.aux_sym_10576.aux_sym_1028 a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← eq_of_complex_lem_966 K a, eq_of_complex_lem_8]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.aux_sym_6328, sub_mulVec, mulVec_sub, mulVec_sub, aux_lem_3051 (q a) (q b), L.aux_eq_lem_10312 a (_ *ᵥ b)]
    abel
  have e1 : aux_decl_274 K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := aux_sym_9029 K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.MatrixDetNs5.complex_eq_lem_651 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : aux_sym_358 D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : aux_sym_5046 D.n ℂ, D.aux_sym_68 D.y₀ * (B * D.aux_sym_68 D.y₀) = B * D.aux_sym_68 D.y₀ →
        (D.aux_sym_68 D.y₀ * (A * B)).trace = (A * D.aux_sym_68 D.y₀ * (B * D.aux_sym_68 D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.aux_sym_68 D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.aux_eq_lem_5927, mul_sub, trace_sub, k _ _ (aux_decl_820 aux_sym_4150 (z a)), k _ _ (aux_decl_820 aux_sym_4150 (z b)), trace_mul_comm, sub_self]
  simp only [eq_of_complex_lem_966]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : aux_sym_8136)
include ch
theorem aux_eq_lem_7897 (hy : y ∈ D.X) : aux_sym_358 D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := aux_eq_lem_9107 ch hy
  show (D.aux_sym_68 D.y₀ * ad D.L ℂ _).trace = _
  rw [L.aux_sym_10576.aux_eq_lem_13733 (aux_lem_273 (aux_sym_7565 ch aux_sym_1524 hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    aux_sym_10665.P.aux_sym_10261 aux_sym_4150 (aux_sym_6568 (aux_sym_1175 ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.aux_sym_68 D.y₀), ← mul_assoc, ← mul_assoc, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150]
theorem aux_eq_lem_10718 (hy : y ∈ D.X) (h : aux_sym_96 φ f y) : K.aux_sym_6987 k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [complex_deriv_lem_99 K hy ((complex_analytic_iff_lem K hy).1 ⟨_, h⟩).differentiableAt, (h.aux_sym_283 K hy).fderiv_eq, T, V, ← eq_of_complex_lem_966 K, ← aux_eq_lem_7897 aux_sym_1524 ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem aux_sym_4658 (aux_sym_5355 : aux_sym_298.auxDef_229) : complexDef_624 := fun D K => by
  refine ⟨complex_analytic_lem_74 K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (eq_of_complex_lem_698 K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => aux_mem_lem_2084 K aux_sym_5355, fun y hy => ⟨fun g => det_eq_of_complex_lem_7 K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => complex_analytic_lem_29 K hy h s, of_complex_analytic_lem_10 K hy n⟩, fun h => nhds_of_complex_lem_9 K hy h s⟩⟩⟩⟩
  · simp only [aux_eq_lem_8122, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [aux_eq_lem_8122, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (complex_analytic_lem_74 K z p).differentiableAt
      (complex_analytic_lem_74 K u p).differentiableAt).symm.trans ?_
    rw [complex_eq_lem_614 K aux_sym_1524, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := aux_sym_216 (RingHom.id ℂ) aux_sym_4150 (aux_sym_7565 ch aux_sym_1524 hy).1 (aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (aux_eq_lem_9107 ch hy), one_mulVec])] at c1 c2
    rw [aux_eq_lem_8122, aux_eq_lem_8122, (K.bij.2 y hy).2.2, aux_sym_9029 K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem aux_eq_lem_7200 (hy : y ∈ D.X) (a : AuxNs120 D G) (t : complexDef_122 D G y y') : aux_sym_192 D G y = y' :=
  (((aux_sym_1524 D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem aux_sym_822 (aux_sym_6407 : N.auxDef_13518) : aux_sym_7375 := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 analyticAt_id)).aux_sym_5420.continuousAt.tendsto.comp (tendsto_nhds_lem_259 ch hy)).comp tendsto_snd)
  refine ⟨aux_eq_lem_7200 aux_sym_1524 hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := aux_decl_327 ch aux_sym_1524 aux_sym_6407 (aux_sym_2164 a (aux_sym_7565 ch aux_sym_1524 hy).1) ((aux_sym_1558 ch aux_sym_1524 hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (aux_sym_2164 a' (aux_sym_7565 ch aux_sym_1524 m).1)
    rw [← aux_sym_1558 ch aux_sym_1524 m a'] at s
    rw [aux_eq_lem_7200 aux_sym_1524 m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : aux_sym_5046 D.n ℂ => D.aux_sym_9256 M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [eq_of_complex_lem_1015]
    exact ((c.tendsto _).comp t1).congr fun b => (eq_of_complex_lem_1015 _ _).symm
  obtain ⟨ψ, p1, p2, aux_sym_838⟩ := aux_sym_47 ch aux_sym_1524 aux_sym_6407 hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← aux_eq_lem_7200 aux_sym_1524 hy a s, aux_eq_lem_7200 aux_sym_1524 hy a t]
  have j := complex_analytic_of_norm_lem_7 (p := D.co D.y₀ y) ((aux_sym_5904.const G).mul (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 analyticAt_id))) D.y₀
  have n := ne_zero_of_complex_lem_39 ch aux_sym_1524 hy a t
  have n' := (eq_of_complex_lem_1015 G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : aux_sym_96 (fun ξ => φ (ψ ξ) / D.aux_sym_9256 (G * D.e2 ξ) D.y₀ ^ k) (aux_decl_659 D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ hx
    rw [aux_decl_659, aux_eq_lem_7200 aux_sym_1524 hx a aux_sym_619, ← aux_sym_2634, ← eq_of_complex_lem_1015]
    exact congrArg (· / _) aux_sym_7014⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (aux_sym_838 Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [aux_eq_lem_10718 K aux_sym_1524 ch hy R, aux_decl_659, aux_eq_lem_7200 aux_sym_1524 hy a t, aux_eq_lem_10718 K aux_sym_1524 ch t.1 h, T, T, aux_sym_10745 (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.aux_sym_9256 (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (aux_sym_838 Z).2, ← eq_of_complex_lem_1015, e,
    mul_div_cancel_right₀ _ n]
  ring

end aux_sym_6671.aux_sym_2962.AuxNs2466
