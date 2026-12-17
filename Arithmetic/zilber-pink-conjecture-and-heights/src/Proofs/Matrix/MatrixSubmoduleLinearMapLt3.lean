import Proofs.Matrix.MatrixFinrankSubmodule41
import Proofs.MvPolynomial.MvpolyPolyMatrix228
import Proofs.Matrix.MatrixSubmoduleLinearMap96
import Proofs.Matrix.MatrixTraceSubmodule6
import Proofs.Matrix.MatrixComplexFilter16

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open Matrix Filter Topology Metric Asymptotics aux_sym_6671.L
open NormedSpace (exp)
open aux_sym_6671.aux_sym_10665 (auxDef_10560 aux_sym_4497)
open aux_sym_6671.W (auxDef_194)
variable {n M : ℕ} {D : AuxStruct54} {𝒲 : Set (aux_sym_3583 D.n ℝ)} {x y Y : aux_sym_3583 D.n ℝ}

theorem aux_sym_9374 {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem analytic_deriv_of_linear_map_lem {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem aux_decl_104 (A : aux_sym_5046 n ℝ) (y : aux_sym_3583 n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := analytic_deriv_of_linear_map_lem (toLin'.toLinearMap.flip y) A t
theorem aux_sym_3390 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem aux_lem_3807 (h : auxDef_194 D) {V : Submodule ℝ (aux_sym_3583 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, aux_sym_8218 a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : aux_sym_8218 a ∈ V) =>
    show aux_sym_8218 _ ∈ V by rw [← aux_eq_lem_7051]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (aux_lem_31391 (U := ⊤)).2
      (fun a m => e.ge m) aux_lem_29828) fun e a m => e.le m
theorem aux_sym_6833 (h : auxDef_194 D) : E.AuxStruct65 D := fun a p => by
  refine ((aux_lem_3807 h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (aux_eq_zero_lem_300 D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [aux_sym_211, m y c, mulVec_zero, add_zero, aux_eq_lem_10312,
      aux_sym_2962.AuxNs4467.aux_sym_3535.aux_decl_187 m (aux_sym_2962.AuxNs4467.aux_mem_lem_72 b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) aux_sym_10665.P.aux_sym_4150 :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (aux_sym_3583 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : aux_sym_5046 D.n ℝ, aux_sym_2962.AuxNs4467.aux_sym_9224 D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (aux_sym_9261 D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((aux_sym_122.aux_lem_24295 aux_sym_10665.P.aux_sym_4150).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, aux_sym_122.aux_lem_31129, neg_eq_zero, aux_eq_lem_3627, ← toBilin'_apply']
        refine b _ ?_
        rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (aux_sym_9261 D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (aux_sym_9261 D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (aux_sym_9261 D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← aux_eq_lem_8861, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (aux_sym_9261 D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : aux_sym_5046 D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def aux_decl_35 : Submodule ℝ (aux_sym_3583 D.n ℝ) := ⨅ (F : aux_sym_3583 D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ aux_sym_5248 D.L ℝ)
theorem aux_iff_lem_348 : Y ∈ aux_decl_35 𝒲 ↔ ∀ F : aux_sym_3583 D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [aux_decl_35, Submodule.mem_iInf, LinearMap.mem_ker, aux_eq_lem_15803]
  rfl
theorem exp_mem_lem_16 (hx : AuxStruct23.complexContinuousNormDef_2) (c : aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 𝒲) (h : Y ∈ aux_decl_35 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := aux_iff_lem_658.1 c
  have aux_sym_1718 : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← aux_sym_8511]; exact exp_mem_lem_9 _ (c1 m)
  have k : ∀ (i : ℕ) (F : aux_sym_3583 D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (aux_sym_3583 D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (ad D.L ℝ Y).mulVecLin x), aux_iff_lem_348.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (aux_sym_1718 t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (aux_decl_104 _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (exp_mem_lem_9 Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have aux_sym_5420 : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (aux_sym_298.MvpolyMatrixNs34.analytic_lem aux_lem_25823 aux_lem_31058 aux_sym_10665.P.aux_sym_4150 u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (aux_sym_5420 _ (aux_sym_1718 t)) (aux_decl_104 _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨aux_sym_5420, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (exp_mem_lem_9 Y (c1 m))).trans this)

theorem aux_lem_28690 (aux_sym_1289 : aux_sym_5566.aux_sym_9564) (hx : AuxStruct23.complexContinuousNormDef_2) (s : auxDef_194 D) (M0 : 0 < M) (c : aux_sym_2902.aux_sym_995 D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → aux_sym_5046 D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, aux_sym_4062 (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => aux_sym_4062 (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (aux_iff_lem_658.1 c.1).1
  have i := aux_sym_1289 D M ℝ M0 (aux_sym_6833 s) (aux_decl_35 𝒲) fun γ u a m => aux_iff_lem_348.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = aux_sym_7426 ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (aux_sym_2902.aux_sym_3653 γ⁻¹ y).symm⟩
    have := aux_iff_lem_348.1 m (fun x => F (aux_sym_7426 ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.AuxNs34.aux_sym_3705 u w))
      (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (aux_sym_7426 ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (aux_sym_7426 ℝ γ *ᵥ x)) ((fderiv ℝ F (aux_sym_7426 ℝ γ *ᵥ y)).comp
        (aux_sym_7426 ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => aux_sym_7426 ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (aux_sym_7426 ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (((aux_lem_8125 D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ aux_decl_35 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := aux_sym_2902.aux_sym_8566.exp_eq_of_submodule_lem (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact exp_mem_lem_16 hx c.1 a m
  refine (aux_lem_3807 s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := aux_sym_2902.aux_sym_8566.exp_eq_of_submodule_lem (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [aux_sym_2902.aux_sym_8566.aux_eq_lem_8174 (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact exp_mem_lem_9 _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (aux_sym_4062 (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((aux_sym_4062 (g k) - 1) *ᵥ aux_sym_8218 v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← eq_of_matrix_lem_481, show aux_sym_4062 (g k - 1) = aux_sym_4062 (g k) - aux_sym_4062 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, aux_eq_lem_4667])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, h_step_8143, h_step_29133⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp h_step_8143.tendsto_atTop
  replace h_step_29133 : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (aux_sym_4062 (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) h_step_29133
  have aux_sym_5955 := fun v : aux_sym_3583 D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp h_step_29133
  obtain ⟨Y, hY⟩ := eq_of_matrix_lem_467 D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (aux_sym_5955 x)).mul t).add (h_step_29133.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((h_step_29133.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← aux_eq_lem_15803, smul_mulVec, aux_sym_8511, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, aux_sym_6328,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      aux_eq_lem_6556 (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ aux_decl_35 𝒲 := aux_iff_lem_348.2 fun F b y v => by
    rw [← hY]
    refine aux_sym_3390 (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (aux_sym_4062 (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((aux_sym_5955 y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (h_step_29133.const_mul p) (h_step_29133.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, aux_eq_zero_lem_1359, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem aux_sym_407 (cn : auxDef_10560) (aux_sym_1289 : aux_sym_5566.aux_sym_9564) (hx : AuxStruct23.complexContinuousNormDef_2) : auxDef_9569 := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.aux_sym_4567.aux_eq_lem_9659 m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.AuxNs199 D (τ ^ j) ∧ aux_sym_4062 (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, aux_sym_4062 (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, aux_eq_lem_4667]; exact ⟨Z.AuxNs34.aux_lem_20394, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', aux_eq_lem_15563]
      exact ⟨Z.AuxNs34.aux_lem_28435 i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have aux_sym_9569 : ∀ j, (a' * aux_sym_4062 τ * a) ^ j = a' * aux_sym_4062 (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, aux_eq_lem_4667, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, aux_eq_lem_15563, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have aux_sym_5026 := fun j => Z.aux_sym_4567.aux_sym_6450 (Z.aux_sym_4567.aux_sym_6450 r' (aux_sym_2962.K.aux_lem_963 (k j).1)) r
  haveI : FirstCountableTopology (aux_sym_5046 D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have aux_sym_1123 : @IsCompact (aux_sym_5046 D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, h_step_5294, t⟩ := aux_sym_9374 aux_sym_1123 (mul_nonsing_inv _ (Z.aux_sym_4567.aux_sym_6450 (Z.aux_sym_4567.aux_sym_6450 r' (aux_sym_2962.K.aux_lem_963 i)) r).1.1) fun j => by
      have := b _ (aux_sym_5026 j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', aux_sym_9569]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine aux_lem_28690 aux_sym_1289 hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, h_step_5294 j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [aux_sym_9569, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end aux_sym_6671.aux_sym_2639.aux_sym_8648
