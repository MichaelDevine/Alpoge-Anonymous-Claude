import Proofs.Matrix.MatrixSubmoduleLinearMapLe12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.MatrixDetNs28
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 aux_sym_6671.aux_sym_298.aux_sym_3719

section
variable {N : ℕ}
def aux_sym_7739 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma det_eq_of_matrix_lem_27 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (aux_sym_7739 a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show aux_sym_7739 a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def aux_decl_357 (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma eq_of_matrix_complex_lem_265 (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    aux_decl_357 x l * aux_sym_7739 a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma det_lem_17 {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (aux_decl_357 x' l').det * M.det = s ^ (N + 1) * (aux_decl_357 x l).det := by
  have : aux_decl_357 x' l' * aux_sym_7739 1 0 M = aux_decl_357 x l * aux_sym_7739 s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [eq_of_matrix_complex_lem_265, eq_of_matrix_complex_lem_265]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, det_eq_of_matrix_lem_27, det_eq_of_matrix_lem_27, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : AuxStruct54}
variable (D) in
def aux_decl_12 : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ := toBilin' (aux_sym_9261 D.L ℂ)
lemma complex_eq_lem_137 (S T : aux_sym_5046 D.n ℂ) (x y : aux_sym_3583 D.n ℂ) : aux_decl_12 D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * aux_sym_9261 D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma complex_eq_lem_383 (a x y : aux_sym_3583 D.n ℂ) : aux_decl_12 D x (ad D.L ℂ a *ᵥ y) = -aux_decl_12 D (ad D.L ℂ a *ᵥ x) y := by
  have e := complex_eq_lem_137 1 (ad D.L ℂ a) x y
  have e' := complex_eq_lem_137 (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 a), neg_mulVec, dotProduct_neg, neg_neg]
lemma eq_of_complex_lem_231 (y : aux_sym_3583 D.n ℝ) (x x' : aux_sym_3583 D.n ℂ) : aux_decl_12 D x (D.pm y *ᵥ x') = aux_decl_12 D (D.aux_sym_68 y *ᵥ x) x' := by
  simp only [aux_eq_lem_4368, complex_eq_lem_656, AuxStruct54.aux_sym_905, map_smul, map_sub, map_add, map_neg, complex_eq_lem_383, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma aux_eq_lem_8134 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_135 (aux_sym_7426 ℝ γ *ᵥ y) = aux_sym_7426 ℂ γ *ᵥ aux_sym_135 y := funext fun i => by
  simp [aux_sym_135, mulVec, dotProduct]
lemma aux_sym_9876 {f f' : aux_sym_3583 D.n ℝ → ℂ} (h : f ∈ D.aux_sym_4913) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.aux_sym_4913 :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
lemma aux_sym_1307 (w : Fin c.N → ℂ) : D.aux_sym_905 D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact eq_of_complex_lem_819 D.mem _
include hc ce

lemma aux_decl_369 (x : aux_sym_3583 D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := eq_of_complex_lem_819 D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • linearMapComplexDef_32 _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (eventually_nhds_mem_lem D.mem (aux_mem_lem_2439 D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (aux_sym_4368 e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ aux_mem_lem_1004).2.2 _ h).1
  rw [← map_smul, (aux_sym_4368 (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma aux_sym_352 {u : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    aux_decl_12 D u (aux_sym_135 (fderiv ℝ c.pt v w)) = I * aux_decl_12 D u (c.B *ᵥ w) := by
  have k := congrArg (aux_decl_12 D u) (aux_sym_3635 hc ce c.B (c.aux_sym_5420.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, aux_lem_31147 c hx⟩) rfl w)
  have r := (rel hc ce aux_mem_lem_1004 (c.bij.1 v h).1).2
  rw [aux_lem_31147 c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := aux_sym_6643 (E := (D.aux_sym_905 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (aux_sym_8728 (aux_mem_lem_2691 (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (aux_sym_135 (c.pt v)) *ᵥ u = I • u := e
  rw [aux_eq_lem_15803, map_sub, sub_mulVec, ← aux_eq_lem_15803, ← aux_eq_lem_15803, e, sub_eq_zero] at z
  rw [aux_eq_lem_10312 (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, complex_eq_lem_383, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (aux_decl_12 D u (aux_sym_135 (fderiv ℝ c.pt v w)) - I * aux_decl_12 D u (c.B *ᵥ w)) * I_mul_I

lemma aux_sym_288 {η : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 D.y₀ *ᵥ η = I • η) :
    D.aux_sym_905 (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce aux_mem_lem_1004 (c.bij.1 v h).1).2
  rw [aux_lem_31147 c h] at r
  have s := shift (aux_sym_1307 c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    aux_sym_9490 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) aux_sym_1400 (aux_sym_8728 D.mem) s η
  have e : ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ η = I • η := e
  refine aux_sym_5336 (E := (D.aux_sym_905 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_8728 (aux_mem_lem_2691 (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, aux_eq_lem_15803 (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.aux_sym_905 (c.pt v) *ᵥ _)) ?_
  simp only [← aux_eq_lem_15803, AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem aux_sym_211 {γ : aux_sym_5527 D.n} (g : auxDef_4889 D.L D.y₀ γ) : D.aux_sym_9256 (aux_sym_7426 ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (aux_sym_47 γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 _ (aux_sym_9938 g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (aux_sym_47 γ (c.pt v))) v
    (c.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt
    ((c.aux_sym_5811 γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (aux_sym_7426 ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (aux_sym_9938 g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (aux_sym_47 γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (aux_sym_47 γ (c.pt v))) (A *ᵥ w) = aux_sym_7426 ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have aux_sym_7858 : ∀ η w, D.aux_sym_905 D.y₀ *ᵥ η = I • η →
      aux_decl_12 D (aux_sym_7426 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = aux_decl_12 D η (c.B *ᵥ w) := fun η w e => by
    have f := aux_sym_288 c hc ce h e
    have p := aux_sym_352 c hc ce m1 (u := aux_sym_7426 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [aux_sym_1112, AuxStruct54.aux_sym_905, aux_sym_47, aux_eq_lem_8134, mulVec_mulVec, ← aux_eq_lem_13218 g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := aux_sym_6643 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400
      (aux_sym_8728 D.mem) (shift (aux_sym_1307 c v)) (aux_sym_1307 c w)
    have z' : ∀ x, aux_decl_12 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_eq_lem_383, z, map_zero]
    rw [e2, aux_eq_lem_8134, complex_eq_lem_137, aux_eq_lem_15457 g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((aux_sym_352 c hc ce h f w).symm.trans p)]
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := aux_decl_369 c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.aux_sym_68 D.y₀ * aux_sym_7426 ℂ γ * D.e2 (c.B *ᵥ v) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀))ᵀ * aux_sym_9261 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = aux_sym_9261 D.L ℂ := aux_lem_10768 fun u x => by
    have b : ∀ s w, aux_decl_12 D (D.aux_sym_68 D.y₀ *ᵥ s) (c.B *ᵥ w) = aux_decl_12 D s (c.B *ᵥ w) := fun s w => by
      rw [← eq_of_complex_lem_231, eq_of_complex_lem_754 (aux_sym_1307 c w)]
    have a := aux_sym_7858 _ (G *ᵥ x) (eq_of_complex_lem_411 D.mem u)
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

omit h c in
theorem aux_sym_3870 (aux_sym_5355 : auxDef_229) : complexDef_385 := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := aux_sym_5355 D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (aux_sym_9876 (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have aux_sym_5420 : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine aux_sym_9876 ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := aux_lem_7335 hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have aux_sym_10368 : AnalyticAt ℂ (fun v => D.aux_sym_9256 (aux_sym_7426 ℂ γ) (c.pt v) ^ k) v := by
    have a : AuxNs5896 ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (aux_sym_378 c.B.mulVecLin v)
    refine ((((((AuxNs5896.const (D.aux_sym_68 D.y₀ * aux_sym_7426 ℂ γ)).mul (((AuxNs5896.const 1).add a).add (a.aux_sym_273.smul (2 : ℂ)⁻¹))).mul
      (.const (D.aux_sym_68 D.y₀))).add (.const (1 - D.aux_sym_68 D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [AuxStruct54.aux_sym_9256, aux_lem_31147 c hx, AuxStruct54.e2]
  have e := det_lem_17 (x := fun i => f i (c.pt v)) (x' := fun i => f i (aux_sym_47 γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (aux_sym_47 γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.aux_sym_9256 (aux_sym_7426 ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (aux_sym_47 γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (aux_sym_47 γ (c.pt v))) v
        (aux_sym_5420 i _ (c.bij.2 _ (aux_sym_9938 g hy)).1).differentiableAt.hasFDerivAt
        (c.aux_sym_5811 γ g v h).differentiableAt.hasFDerivAt).unique
          ((aux_sym_10368.differentiableAt.hasFDerivAt.mul (aux_sym_5420 i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (aux_sym_9938 g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := aux_sym_211 c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end aux_sym_6671.aux_sym_298.MatrixDetNs28
