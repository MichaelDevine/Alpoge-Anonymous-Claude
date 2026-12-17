import Proofs.Derivation.DerivationMvpolyMatrixDefs2
import Proofs.MvPolynomial.MvpolyMatrixDetEq78

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_67.G
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 det_eq_of_matrix_lem_27)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)

def aux_sym_4684 {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem aux_eq_lem_9646 {a : ℕ} (M : aux_sym_5046 a ℂ) : aux_sym_4684 M = M.det := dif_pos rfl
theorem aux_eq_lem_13238 {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    aux_sym_4684 (M * N) = aux_sym_4684 M * aux_sym_4684 N := by subst h h'; simp only [aux_eq_lem_9646, det_mul]
theorem det_complex_of_matrix_lem_5 {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : aux_sym_5046 (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : aux_sym_5046 (b + 1) ℂ).det * aux_sym_4684 M := by
  obtain rfl := Nat.succ.inj e
  rw [aux_eq_lem_9646, ← one_mul M.det, ← det_eq_of_matrix_lem_27 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [aux_sym_7739, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [aux_sym_7739, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem aux_decl_53 {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : AuxStruct54} (c : AuxStruct68 D) (c' : AuxStruct68 D') (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_12298 (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : aux_sym_79 (β * α) y = aux_sym_79 β (aux_sym_79 α y) :=
  (congrArg (· *ᵥ y) (L.aux_eq_lem_15563 β α)).trans (mulVec_mulVec _ _ _).symm
theorem aux_lem_7875 : aux_sym_79 (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_lem_21038 : D.Hom D 1 := ⟨by simp, fun _ h => (aux_lem_7875 (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def aux_sym_5531 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : aux_sym_3583 D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (aux_sym_79 α (c.pt v))) (c.cd y)).toLinearMap
theorem linear_map_eq_of_complex_lem_4 (c₁ : AuxStruct68 D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    aux_sym_5531 c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ aux_lem_7875).trans (e v m))).fderiv
theorem aux_eq_lem_9159 (h : y ∈ D.X) : aux_sym_5531 c c 1 y = 1 := (linear_map_eq_of_complex_lem_4 c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem aux_eq_lem_12239 (c₁ : AuxStruct68 D) (h : y ∈ D.X) : aux_sym_5531 c c₁ 1 y = aux_sym_5531 c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (aux_sym_298.aux_sym_3719.left c₁) (aux_sym_298.aux_sym_3719.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (aux_sym_298.aux_sym_3719.aux_lem_31147 c m))⟩
  rw [linear_map_eq_of_complex_lem_4 c c₁ e h, linear_map_eq_of_complex_lem_4 c c₁ e aux_sym_4150]
include hc ce
theorem linear_map_deriv_of_matrix_lem (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (aux_sym_4062 α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (aux_sym_4062 α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((aux_sym_4062 α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (aux_sym_4062 α).map ofReal * D.aux_sym_905 (c.pt v) = D'.aux_sym_905 (aux_sym_4062 α *ᵥ c.pt v) * (aux_sym_4062 α).map ofReal := by
    rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, L.complex_eq_lem_106, L.complex_eq_lem_106]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.aux_eq_lem_6556 a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (aux_sym_4062 α).map ofReal * D.pm (c.pt v) = D'.pm (aux_sym_4062 α *ᵥ c.pt v) * (aux_sym_4062 α).map ofReal := by
    simp only [AuxStruct54.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, aux_sym_4062 α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize aux_sym_4062 α = g at *
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (F.restrictScalars ℝ) _).comp
      (aux_sym_298.MvpolyMatrixNs34.analytic_lem hc ce aux_sym_4150 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, aux_sym_1112, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, aux_sym_1112, L.eq_of_matrix_lem_759, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem aux_lem_31202 (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (aux_sym_79 α (c.pt v))) v :=
  let ⟨_, e, _⟩ := aux_sym_53 c' hc ce (a.2 _ (c.bij.1 v h).1)
  (linear_map_deriv_of_matrix_lem c c' hc ce a h e).differentiableAt
theorem aux_decl_49 (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : aux_sym_3583 D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (aux_sym_79 α y))) : fderiv ℂ (fun v => f (aux_sym_79 α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (aux_sym_79 α y))).comp (fderiv ℂ (fun v => c'.cd (aux_sym_79 α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (aux_sym_79 α (c.pt v))) d.hasFDerivAt (aux_lem_31202 c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem eq_of_matrix_lem_265 (c'' : AuxStruct68 E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    aux_sym_5531 c c'' (β * α) y = aux_sym_5531 c' c'' β (aux_sym_79 α y) * aux_sym_5531 c c' α y := by
  simp only [aux_sym_5531, aux_lem_12298]
  rw [aux_decl_49 c c' hc ce a h (f := fun x => c''.cd (aux_sym_79 β x)) (aux_lem_31202 c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem mem_of_complex_lem_159 (a : D.Hom D' α) {f : aux_sym_3583 D'.n ℝ → ℂ} (m : f ∈ D'.aux_sym_4913) : (fun y => f (aux_sym_79 α y)) ∈ D.aux_sym_4913 := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (aux_sym_6589 : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v aux_sym_6589).1)
  obtain ⟨A, p, e⟩ := (aux_sym_4062 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c').1 o).comp (fun v m => (aux_lem_31202 c c' hc ce a m).differentiableWithinAt) fun v aux_sym_6589 => (mm v aux_sym_6589).1).congr
    fun v aux_sym_6589 => congrArg f (mm v aux_sym_6589).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (aux_sym_79 α y) (a.2 y hy)).trans ?_⟩
  have : ‖aux_sym_79 α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem aux_mem_lem_1875 (aux_sym_5355 : aux_sym_298.auxDef_229) (a : D.Hom D' α) (q p) : (fun y => aux_sym_5531 c c' α y q p) ∈ aux_sym_10006 D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', h_step_48525, -, h3, -⟩ := And.intro (aux_sym_5355 D c) (aux_sym_5355 D' c')
  exact aux_sym_9876 ((h1 _).1 (h2 (fun v => c'.cd (aux_sym_79 α (c.pt v)) q) ((h1 _).2
    (aux_sym_9876 (mem_of_complex_lem_159 c c' hc ce a ((h_step_48525 _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (aux_lem_31202 c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem aux_mem_lem_1981 (aux_sym_5355 : aux_sym_298.auxDef_229) (a : D.Hom D' α) : (fun y => aux_sym_4684 (aux_sym_5531 c c' α y)) ∈ aux_sym_10006 D := by
  simp only [aux_sym_4684]
  split_ifs with e
  · simp only [det_apply']
    exact aux_sym_5526 _ fun σ => (aux_sym_10006 D).smul_mem (x := fun y => ∏ i, aux_sym_5531 c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => aux_sym_5531 c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => aux_mem_lem_1875 c c' hc ce aux_sym_5355 a _ i) _
  exact zero_mem _
theorem aux_eq_lem_10873 {g : aux_sym_5046 D.n ℚ} (a : D.AuxNs199 D g) (h : y ∈ D.X) : D.aux_sym_9256 (aux_decl_38 g) y * aux_sym_4684 (aux_sym_5531 c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := aux_sym_53 c hc ce (a.2.2.2 y h)
  rw [aux_eq_lem_9646, show aux_sym_5531 c c g y = G * ((aux_sym_4062 g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (linear_map_deriv_of_matrix_lem c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show aux_decl_38 g = (aux_sym_4062 g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine aux_sym_7103.P.aux_sym_211 c hc ce (aux_sym_7103.P.aux_sym_5026 a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (aux_eq_lem_10161 (aux_sym_7103.P.aux_sym_5026 a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (aux_eq_lem_4174 h x))))))

theorem aux_sym_7180 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) : auxDef_12483 := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using aux_sym_1771
  have i : ∀ {D D' : AuxStruct54} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : AuxStruct68 D) (c' : AuxStruct68 D'), ∀ y ∈ D.X,
      aux_sym_5531 c' c β (aux_sym_79 α y) * aux_sym_5531 c c' α y = 1 := fun a b e c c' y h => by rw [← eq_of_matrix_lem_265 c c' hc ce c a b h, e, aux_eq_lem_9159 c h]
  have n : ∀ (c : AuxStruct68 D) (c' : AuxStruct68 D'), c.N = c'.N := fun c c' => (aux_decl_53 (i a b e1 c c' _ aux_sym_4150)).antisymm (aux_decl_53 (i b a e2 c' c _ aux_sym_4150))
  have u : ∀ (c : AuxStruct68 D) (c' : AuxStruct68 D'), ∀ y ∈ D.X, aux_sym_4684 (aux_sym_5531 c' c β (aux_sym_79 α y)) * aux_sym_4684 (aux_sym_5531 c c' α y) = 1 := fun c c' y h => by
    rw [← aux_eq_lem_13238 (n c c') (n c c').symm, i a b e1 c c' y h, aux_eq_lem_9646, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (aux_sym_4684 (aux_sym_5531 (ch D) (ch D') α y))⁻¹ else 1, aux_sym_9876 (mem_of_complex_lem_159 (ch D) (ch D') hc ce a
    (aux_mem_lem_1981 _ _ hc ce aux_sym_5355 b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, aux_sym_9876
      (aux_mem_lem_1981 _ _ hc ce aux_sym_5355 a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => mem_of_complex_lem_159 (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [aux_eq_lem_9159 _ h, aux_eq_lem_9646, det_one, inv_one]
  · have := (eq_of_matrix_lem_265 _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ eq_of_matrix_lem_265 (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (aux_eq_lem_13238 (n _ _).symm rfl _ _).symm.trans ((congrArg aux_sym_4684 this).trans (aux_eq_lem_13238 rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show aux_sym_79 g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (aux_eq_lem_10873 (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (aux_eq_lem_10873 (y := aux_sym_79 α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, aux_sym_4684 (aux_sym_5531 c c' α y) = aux_sym_4684 (aux_sym_5531 (ch D') c' 1 D'.y₀) * aux_sym_4684 (aux_sym_5531 c (ch D) 1 D.y₀) * aux_sym_4684 (aux_sym_5531 (ch D) (ch D') α y) := fun y h => by
    have := eq_of_matrix_lem_265 c (ch D) hc ce (ch D') aux_lem_21038 a h
    rw [Matrix.mul_one, aux_lem_7875, aux_eq_lem_12239 c _ h] at this
    rw [mul_right_comm, mul_assoc, ← aux_eq_lem_13238 (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← aux_eq_lem_12239 _ c' (a.2 y h),
      ← aux_eq_lem_13238 ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg aux_sym_4684 ((congrArg (aux_sym_5531 c c' · y) α.one_mul.symm).trans (eq_of_matrix_lem_265 c _ hc ce c' a aux_lem_21038 h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ aux_sym_4150).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ aux_sym_4150))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (det_complex_of_matrix_lem_5 _ (fun i => f i (aux_sym_79 α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (aux_sym_79 α y)) (Pi.single p 1)) _)
  rw [aux_decl_49 c c' hc ce a h (((aux_sym_8271 c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end aux_sym_6671.aux_sym_67.G
