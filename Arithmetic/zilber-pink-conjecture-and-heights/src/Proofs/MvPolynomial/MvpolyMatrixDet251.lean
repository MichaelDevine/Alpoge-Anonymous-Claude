import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.Matrix.MatrixDetLinearMapEq20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.MvpolyMatrixNs34
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_2832.aux_sym_5475

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def AuxNs5896 (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma AuxNs5896.mul (a : AuxNs5896 𝕜 F x) (b : AuxNs5896 𝕜 G x) : AuxNs5896 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma AuxNs5896.aux_sym_192 (a : AuxNs5896 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma AuxNs5896.const (M : Matrix κ κ A) : AuxNs5896 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma AuxNs5896.add (a : AuxNs5896 𝕜 F x) (b : AuxNs5896 𝕜 G x) : AuxNs5896 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma AuxNs5896.aux_sym_60 (a : AuxNs5896 𝕜 F x) (b : AuxNs5896 𝕜 G x) : AuxNs5896 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma AuxNs5896.aux_sym_191 (a : AuxNs5896 𝕜 F x) : AuxNs5896 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma AuxNs5896.smul (a : AuxNs5896 𝕜 F x) (s : A) : AuxNs5896 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma AuxNs5896.aux_sym_273 (a : AuxNs5896 𝕜 F x) : AuxNs5896 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma AuxNs5896.det (a : AuxNs5896 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma AuxNs5896.aux_decl_130 (a : AuxNs5896 𝕜 F x) (d : (F x).det ≠ 0) : AuxNs5896 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (AuxNs5896.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma AuxNs5896.ad {n : ℕ} (L : MatrixSumStruct n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : AuxNs5896 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma aux_sym_378 {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma aux_decl_946 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma aux_mem_lem_2439 {n : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) : 0 ∈ Lie.aux_decl_65 L J :=
  ⟨zero_mem _, by rw [aux_eq_lem_15803, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact aux_sym_5952.2⟩

lemma eventually_nhds_mem_lem {n : ℕ} {L : MatrixSumStruct n} {J b₀ : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (h : b₀ ∈ Lie.aux_decl_65 L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.aux_decl_65 L J := by
  have cS : Continuous fun b => Lie.aux_sym_9137 L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((AuxNs5896.const _).mul ((AuxNs5896.const 1).aux_sym_60 (AuxNs5896.ad (𝕜 := ℝ) L analyticAt_id).aux_sym_273) i j).continuousAt
  refine (aux_sym_2281.MatrixTraceNs6.aux_decl_194 (X := aux_sym_3583 n ℝ) (V := aux_sym_3583 n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.aux_sym_9137 L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.aux_sym_9137 L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.aux_sym_9137 L J)ᵀ = Lie.aux_sym_9137 L J from aux_sym_5952.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym aux_sym_5952 m, ← mul_assoc, sym aux_sym_5952 m, mul_assoc]

variable {D : AuxStruct54} (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
include hc ce

theorem analytic_lem {y₁ y : aux_sym_3583 D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : AuxNs5896 ℝ D.aux_sym_905 y := .ad D.L (aux_sym_378 (linearMapComplexDef_12 D.n) y)
  have p : AuxNs5896 ℝ D.pm y := ((a.smul I).aux_sym_60 a.aux_sym_273).smul _
  exact ((((p.mul (.const _)).add (((AuxNs5896.const 1).aux_sym_60 p).mul (.const _))).aux_decl_130 (aux_sym_8781 hc ce h₁ h)).aux_sym_192
    (p.aux_sym_192 analyticAt_const)).const_smul (c := I)

theorem aux_sym_3635 {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → aux_sym_3583 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : aux_sym_3583 D.n ℂ}
    (hz : z = aux_sym_135 D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ aux_sym_135 (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ aux_sym_135 (pt v) =
      I • (aux_sym_135 (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : aux_sym_5046 D.n ℂ) {y : ℝ → aux_sym_3583 D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => aux_sym_135 (pt (v + t • w))) (aux_sym_135 (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (linearMapComplexDef_12 D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce aux_mem_lem_1004 h1).2
  have s : D.aux_sym_905 (pt (v + t • w)) *ᵥ aux_sym_135 (pt (v + t • w)) = 0 := by
    have := aux_eq_lem_10312 (L := D.L) (aux_sym_135 (pt (v + t • w))) (aux_sym_135 (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, aux_eq_lem_10312 z, aux_eq_lem_10312 (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem aux_decl_24 {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → aux_sym_3583 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = aux_sym_135 D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := aux_sym_3635 hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce aux_mem_lem_1004 h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, aux_eq_lem_15803 (I • _), map_smul (aux_sym_5248 D.L ℂ), smul_mulVec, ← aux_eq_lem_15803] at b
  have e := (aux_sym_4368 (L := D.L) (J := -pt v) (ξ := aux_sym_135 (fderiv ℝ pt v w) + I • aux_sym_135 (fderiv ℝ pt v (I • w))) (by
    rw [aux_eq_lem_15104 (-_), map_neg, aux_eq_lem_15803, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine aux_sym_5336 (E := (D.aux_sym_905 (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_8728 (aux_mem_lem_2691 h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, aux_eq_lem_15803 (_ - z), map_sub, sub_mulVec, ← aux_eq_lem_15803 z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.aux_sym_905 (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ aux_sym_135 (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (auxDef_13428 D.n) e
  rw [aux_eq_lem_7149, Lie.aux_sym_6817, aux_eq_lem_3167, aux_eq_lem_3167, Lie.aux_sym_1028, aux_eq_lem_15803, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (aux_sym_1335 : complexDef_17) (D : AuxStruct54) : Nonempty (AuxStruct68 D) := by
  obtain ⟨bij, aux_sym_3836, aux_sym_2926, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have aux_sym_8411 : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have aux_sym_5919 : ∀ v, D.aux_sym_905 D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact eq_of_complex_lem_819 D.mem x
  have aux_sym_2593 : ∀ ξ, D.aux_sym_905 D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, eq_of_complex_lem_754 e⟩) = ξ := by simp [T]
    rw [← this, aux_sym_8411]
  have h_step_2207 := LinearMap.toMatrix'_mulVec T
  let R := linearMapComplexDef_32 D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.AuxNs3026 D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.aux_decl_65 D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ aux_mem_lem_1004).2.2 _ h).1.trans (aux_sym_4368 (aux_sym_5919 v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.aux_decl_65 D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := aux_sym_187 hc ce aux_mem_lem_1004 h
    have : R (cd y) = a := by
      change linearMapComplexDef_32 _ (T (F _)) = a
      rw [aux_sym_2593 _ (rel hc ce aux_mem_lem_1004 h).1, e2, Lie.aux_sym_6817, aux_eq_lem_7149]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have aux_sym_838 : ∀ v ∈ R ⁻¹' Lie.aux_decl_65 D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (aux_sym_8411 v)
  have aux_sym_6895 : ∀ v, AuxNs5896 ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (aux_sym_378 R v)
  have op : IsOpen (R ⁻¹' Lie.aux_decl_65 D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((aux_sym_378 R v).continuousAt.eventually (eventually_nhds_mem_lem D.mem h)).mono fun x hx => hx (aux_sym_4368 (aux_sym_5919 x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.aux_decl_65 D.L D.y₀) := fun v h =>
    ((((AuxNs5896.const 1).aux_sym_60 (aux_sym_6895 v)).aux_decl_130 (aux_sym_303 h)).mul ((AuxNs5896.const 1).add (aux_sym_6895 v))).aux_sym_192 analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (aux_sym_378 (F.restrictScalars ℝ) _).comp (analytic_lem hc ce aux_mem_lem_1004 h)
  have c : ∀ v ∈ R ⁻¹' Lie.aux_decl_65 D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    aux_decl_24 hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (h_step_2207 x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.aux_decl_65 D.L D.y₀, pt, cd, ⟨op, aux_sym_3836.linear_preimage R, ?_,
    fun v w e => inj (by rwa [h_step_2207, h_step_2207] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, h_step_2207, eq_of_complex_lem_754 (aux_sym_5919 v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, aux_sym_838 v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (h_step_2207 _).trans (aux_sym_2593 _ (rel hc ce aux_mem_lem_1004 h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (aux_sym_4368 (aux_sym_5919 v)).2, ← (aux_sym_4368 (aux_sym_5919 w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage aux_sym_2926
  let g := LinearMap.toContinuousLinearMap (aux_sym_7426 ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (aux_sym_47 γ (pt v))) (R ⁻¹' Lie.aux_decl_65 D.L D.y₀) := fun v h => by
    have m := aux_sym_9938 hγ (p1 v h).1
    obtain ⟨m1, aux_sym_1112⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (aux_sym_47 γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (aux_sym_47 γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (aux_sym_9938 hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) aux_sym_838))
    have aux_sym_7858 : ∀ w, fderiv ℝ pt (cd (aux_sym_47 γ (pt v))) (fderiv ℝ (fun v => cd (aux_sym_47 γ (pt v))) v w) =
        aux_sym_7426 ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (aux_decl_946 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (aux_sym_47 γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (aux_sym_47 γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [aux_sym_7858, c v h, c _ m1, aux_sym_7858, aux_sym_1112, mulVec_neg, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_13218 hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => aux_sym_1335 _ _ _ op (differentiableOn_pi.1 d p) v h

theorem aux_sym_6753 (aux_sym_1335 : complexDef_17) : auxDef_11976 := fun D => by
  obtain ⟨c⟩ := ex hc ce aux_sym_1335 D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : aux_sym_3583 D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : aux_sym_3583 D.n P → aux_sym_5046 D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, AuxStruct54.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have aux_sym_5944 : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (aux_sym_5944 v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (aux_sym_5944 v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (aux_sym_47 γ.1 (c.pt v)), (Units.coeHom _).comp (D.aux_sym_5807 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, aux_eq_lem_1629 D.mem⟩⟩
  · exact (congrArg c.cd (congrFun aux_sym_2281.aux_sym_2678.aux_sym_324 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (aux_sym_9938 (aux_lem_7335 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.aux_sym_5811 _ (aux_lem_7335 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (aux_sym_2281.aux_sym_2678.aux_sym_10662 _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact aux_eq_lem_2314 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact eq_of_complex_lem_819 D.mem _)
    exact congrFun (congrFun this p) q

end aux_sym_6671.aux_sym_298.MvpolyMatrixNs34
