import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixDetComplexEq40
import Proofs.MvPolynomial.MvpolyMatrixDet251
import Proofs.Matrix.MatrixDetSubalgebra2
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2466
open Matrix Complex Filter Topology NormedSpace
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238 aux_sym_8136)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4 aux_sym_2164 aux_lem_273)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_sym_7565 E aux_eq_lem_16433)
open aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 (AuxNs5896)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {ξ η Z Z' : aux_sym_3583 D.n ℂ} {f f' g : aux_sym_6710 D} {φ ψ : aux_sym_3583 D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem aux_decl_33 (v : aux_sym_3583 D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem aux_eq_lem_10227 (v : aux_sym_3583 D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_1058 (G : aux_sym_5046 D.n R) (v : aux_sym_3583 D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem aux_lem_16091 {G : aux_sym_5046 D.n R} (h : AuxNs120 D G) : AuxNs120 D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : aux_sym_3583 D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      aux_eq_lem_1058, aux_eq_lem_10227, aux_eq_lem_10227, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [aux_decl_33 v]
  simp only [mulVec_sum, mulVec_smul, L.sum_eq_of_finset_lem_161, L.aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem aux_lem_29022 {G : aux_sym_5046 D.n ℝ} (h : AuxNs120 D G) : AuxNs120 D (G.map ofReal) := aux_lem_16091 ofRealHom h
theorem aux_lem_2154 {G : aux_sym_5046 D.n ℝ} (h : G *ᵥ x ∈ D.X) : complexDef_122 D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.eq_of_matrix_lem_759, sub_self, mulVec_zero]⟩

theorem aux_eq_lem_300 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.MatrixDetNs5.complex_eq_zero_lem_38 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) h)).trans (zero_mulVec _)
  simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem aux_eq_lem_14637 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ aux_sym_135 D.y₀ = I • ξ := by rw [L.aux_eq_lem_10312, N.MatrixDetNs5.aux_eq_lem_7965 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) h, neg_smul, neg_neg]
  simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.MatrixDetNs5.aux_sym_6513,
    smul_zero, add_zero]
theorem complex_eq_zero_lem_3 (k : D.pm D.y₀ *ᵥ η = η) : D.aux_sym_68 D.y₀ * ad D.L ℂ η = 0 := by
  have a := aux_sym_10665.P.aux_sym_10261 aux_sym_4150 k
  have b := aux_sym_10665.P.aux_sym_10261 aux_sym_4150 (w := -η) (by rw [mulVec_neg, k])
  rw [AuxStruct54.e2, L.aux_eq_lem_14178, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [AuxStruct54.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem aux_lem_23233 (A B : aux_sym_5046 D.n ℂ) {G : ℝ → aux_sym_5046 D.n ℂ} {G' : aux_sym_5046 D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : aux_sym_5046 D.n ℂ) : HasDerivAt (F := N.aux_sym_6047 D.n) (fun t => (A * G t * B + C : aux_sym_5046 D.n ℂ)) (A * G' * B : aux_sym_5046 D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem deriv_exp_lem {n : ℕ} (A : aux_sym_5046 n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev aux_decl_311 (v : aux_sym_3583 D.n ℝ) (t : ℝ) : aux_sym_5046 D.n ℝ := exp (ad D.L ℝ (t • v))
theorem aux_eq_lem_14041 (v : aux_sym_3583 D.n ℝ) : aux_decl_311 D v 0 = 1 := by rw [aux_decl_311, zero_smul, L.aux_eq_zero_lem_1359, NormedSpace.exp_zero]
theorem complex_deriv_lem_120 (v : aux_sym_3583 D.n ℝ) (i j) : HasDerivAt (fun t => (aux_decl_311 D v t).map ofReal i j) (ad D.L ℂ (aux_sym_135 v) i j) 0 := by
  simp only [aux_decl_311, L.aux_sym_8511, L.complex_eq_lem_106]
  exact (deriv_exp_lem _ i j).ofReal_comp
theorem aux_lem_25766 (v : aux_sym_3583 D.n ℝ) (t : ℝ) : aux_sym_10665.aux_sym_4497 D (aux_decl_311 D v t) := L.exp_mem_lem_10 D _
theorem tendsto_nhds_lem_183 (v : aux_sym_3583 D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => aux_decl_311 D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (aux_lem_25766 v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [aux_eq_lem_14041, one_mulVec])
  simp only [aux_decl_311, L.aux_sym_8511]
  exact (L.continuous_exp_lem_8 _).matrix_mulVec continuous_const
theorem det_trace_lem {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : aux_sym_5046 n ℂ) ∧
    ∀ V : aux_sym_5046 n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : aux_sym_5046 n ℂ) :=
    (AuxNs5896.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.MatrixDetNs5.aux_decl_204 (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : aux_sym_3583 D.n ℂ) : aux_sym_3583 D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : aux_sym_3583 D.n ℂ) : ℂ := (D.aux_sym_68 D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.aux_sym_68 D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : aux_sym_3583 D.n ℂ) (φ : aux_sym_3583 D.n ℂ → ℂ) (ξ : aux_sym_3583 D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def aux_sym_687 (k : ℕ) (Z : aux_sym_3583 D.n ℂ) (f : aux_sym_6710 D) : aux_sym_6710 D := fun y => aux_sym_2682 D k (re ∘ Z) f y + I * aux_sym_2682 D k (im ∘ Z) f y
def aux_sym_96 (φ : aux_sym_3583 D.n ℂ → ℂ) (f : aux_sym_6710 D) (y : aux_sym_3583 D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem eq_of_complex_list_lem_5 (w : List (aux_sym_3583 D.n ℂ)) : aux_sym_3864 D k (Z :: w) f = aux_sym_687 D k Z (aux_sym_3864 D k w f) := rfl
theorem eq_of_complex_list_lem (w : List (aux_sym_3583 D.n ℂ)) : aux_sym_3864 D k (w ++ [Z]) f = aux_sym_3864 D k w (aux_sym_687 D k Z f) := List.foldr_append
theorem aux_lem_22749 (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.aux_sym_5935, L.aux_sym_8511, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem complex_deriv_eq_lem_5 (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, complex_eq_zero_lem_3 e, aux_eq_lem_300 (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem complex_analytic_lem_121 {v : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (aux_sym_3583 D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem complex_analytic_lem_107 (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : aux_sym_9621 (subalgebraComplexAnalyticDef_2 ξ) fun v : aux_sym_3583 D.n ℂ => v := complex_analytic_iff_lem_4.2 analyticAt_id
  (complex_analytic_lem_121 h (complex_analytic_iff_lem_4.1 ((aux_sym_5904.const _).aux_sym_192 ((aux_sym_9621.e2 i.aux_sym_191).aux_sym_192 (aux_sym_9621.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((aux_sym_5904.const _).mul ((aux_sym_9621.e2 i).mul (aux_sym_5904.const _))) j j)).mul h)
theorem aux_sym_96.self (h : aux_sym_96 φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem aux_sym_96.congr (h : aux_sym_96 φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : aux_sym_96 φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : aux_sym_8136)
include ch
theorem aux_sym_1175 (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ aux_sym_4150).2 x hx).1
theorem aux_eq_lem_1995 {G : aux_sym_5046 D.n ℂ} (t : complexDef_122 D G D.y₀ y) (e : G *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ aux_sym_4150).2 y t.1).2.2.1
  have z : D.pm y * D.aux_sym_68 y = 0 := (N.MatrixDetNs5.aux_eq_zero_lem_471 (N.MatrixDetNs5.aux_eq_lem_11842 (N.MatrixDetNs5.aux_sym_8728 t.1))).2
  have h : D.pm y *ᵥ D.aux_sym_68 y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ aux_sym_135 y = 0 from N.MatrixDetNs5.aux_eq_zero_lem_293 (N.MatrixDetNs5.aux_sym_6513 _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ aux_sym_135 D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [AuxStruct54.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem tendsto_nhds_lem_259 (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ aux_sym_4150).1 y hy
theorem aux_sym_96.aux_sym_3679 (h : aux_sym_96 φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ aux_sym_96 φ f x :=
  (eventually_mem_nhdsWithin).and
    (((tendsto_nhds_lem_259 ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem aux_eq_lem_9107 (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  aux_sym_298.aux_sym_9507.aux_eq_lem_2314 D.mem (N.MatrixDetNs5.aux_eq_lem_7965 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) (aux_sym_1175 ch hx))

variable (aux_sym_1524 : auxDef_11238)
include aux_sym_1524
theorem aux_eq_lem_13875 (hx : x ∈ D.X) : D.aux_sym_9256 1 x = 1 := by
  rw [aux_sym_10665.P.eq_of_complex_lem_1033, aux_sym_10665.P.aux_eq_lem_16056 (by rw [one_mul, (aux_sym_7565 ch aux_sym_1524 hx).2.2, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150]), det_one]
theorem ne_zero_of_complex_lem_39 {G : aux_sym_5046 D.n ℂ} (hx : x ∈ D.X) (a : AuxNs120 D G) (t : complexDef_122 D G x y) : D.aux_sym_9256 G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((aux_eq_lem_16433 ch aux_sym_1524 hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, aux_eq_lem_13875 ch aux_sym_1524 hx]))
theorem deriv_lem_24 (v : aux_sym_3583 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.aux_sym_9256 ((aux_decl_311 D v t).map ofReal) x) (la D (aux_sym_135 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_trace_lem (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (aux_lem_23233 (D.aux_sym_68 D.y₀) (E D x * D.aux_sym_68 D.y₀) (complex_deriv_lem_120 v) (1 - D.aux_sym_68 D.y₀)) (by
    rw [aux_eq_lem_14041, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (aux_sym_7565 ch aux_sym_1524 hx).2.2, aux_sym_10665.P.aux_eq_lem_9013 aux_sym_4150,
      add_sub_cancel])
  simp only [AuxStruct54.aux_sym_9256, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (aux_sym_6407 : N.auxDef_13518)
include aux_sym_6407
theorem deriv_lem_39 (v : aux_sym_3583 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (aux_decl_311 D v t *ᵥ x)) (V D (aux_sym_135 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := aux_sym_6407 D _ aux_sym_4150 _ aux_sym_4150
  have i := aux_eq_lem_9107 ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := aux_sym_7565 ch aux_sym_1524 hx
  have aux_sym_10146 := aux_lem_273 c1 i'
  have d := aux_lem_23233 (D.e2 (-D.co D.y₀ x)) (E D x) (complex_deriv_lem_120 v) 0
  have e : (1 : aux_sym_5046 D.n ℂ) = D.e2 (-D.co D.y₀ x) * (aux_decl_311 D v 0).map ofReal * E D x + 0 := by
    rw [aux_eq_lem_14041, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (aux_decl_311 D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : aux_sym_5046 D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((aux_sym_1524 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [aux_sym_10146.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := aux_lem_25766 v s
    have a1 : AuxNs120 D (D.e2 (-D.co D.y₀ x) * (aux_decl_311 D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact aux_sym_2164 (aux_sym_2164 aux_sym_10146 (aux_lem_29022 r.1)) c1
    obtain ⟨y, -, aux_sym_2778, y2⟩ := hs a1
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_7565 ch aux_sym_1524 aux_sym_2778.1
    refine (aux_eq_lem_1995 ch ((m _ aux_sym_4150 _ _ aux_sym_8407 aux_sym_6691 _ _ c1).1 ((m _ aux_sym_4150 _ _ a1 aux_sym_2778 _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ aux_sym_4150 _ _ c1 c2 _ _ (aux_lem_29022 r.1)).1 (aux_lem_2154 (r.2 x hx))
    · rw [← mulVec_mulVec, aux_eq_lem_14637 (aux_sym_1175 ch aux_sym_2778.1), mulVec_add, mulVec_smul, aux_eq_lem_14637 (aux_sym_1175 ch hx), aux_eq_lem_300 (aux_sym_1175 ch hx) (aux_sym_1175 ch aux_sym_2778.1),
        smul_add, add_assoc]
    · rw [mulVec_add, aux_sym_1175 ch hx, aux_sym_1175 ch aux_sym_2778.1]
theorem aux_eq_lem_2397 (v : aux_sym_3583 D.n ℝ) (hx : x ∈ D.X) (h : aux_sym_96 φ f x) : aux_sym_2682 D k v f x = T D k (aux_sym_135 v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (aux_decl_311 D v 0 *ᵥ x) := by rw [aux_eq_lem_14041, one_mulVec]
  have j : D.aux_sym_9256 ((aux_decl_311 D v 0).map ofReal) x = 1 := by rw [aux_eq_lem_14041, Matrix.map_one _ ofReal_zero ofReal_one, aux_eq_lem_13875 ch aux_sym_1524 hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (deriv_lem_39 ch aux_sym_1524 aux_sym_6407 v hx) e).fun_div
    ((deriv_lem_24 ch aux_sym_1524 v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((tendsto_nhds_lem_183 v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem aux_eq_lem_4689 (hx : x ∈ D.X) (h : aux_sym_96 φ f x) : aux_sym_687 D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [aux_sym_687, aux_eq_lem_2397 ch aux_sym_1524 aux_sym_6407 _ hx h, aux_eq_lem_2397 ch aux_sym_1524 aux_sym_6407 _ hx h, add_comm, ← aux_lem_22749]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 Z).symm)
theorem aux_sym_96.aux_sym_4684 (h : aux_sym_96 φ f y) (hy : y ∈ D.X) : aux_sym_96 (T D k Z φ) (aux_sym_687 D k Z f) y :=
  ⟨complex_analytic_lem_107 h.1, (h.aux_sym_3679 ch hy).mono fun _ a => aux_eq_lem_4689 ch aux_sym_1524 aux_sym_6407 a.1 a.2⟩
theorem complex_lem_305 {G : aux_sym_5046 D.n ℝ} (r : aux_sym_10665.aux_sym_4497 D G) (hy : y ∈ D.X) : ∃ Ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := aux_sym_6407 D _ aux_sym_4150 _ (r.2 y hy)
  have m := fun G y a t => ((aux_sym_1524 D).2.2 _ aux_sym_4150).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => aux_sym_2164 (aux_lem_29022 r.1) (aux_sym_7565 ch aux_sym_1524 hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (aux_sym_7565 ch aux_sym_1524 hx).1 (aux_sym_7565 ch aux_sym_1524 hx).2.1).2.1 _ _ (aux_lem_29022 r.1)).1 (aux_lem_2154 (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.aux_sym_6047 D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : aux_sym_5046 D.n ℂ))
    (D.co D.y₀ y) := (((aux_sym_5904.const _).mul (aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 analyticAt_id))).mul (aux_sym_5904.const _)).aux_sym_5420
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (tendsto_nhds_lem_259 ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := aux_sym_2164 (c x hx) (aux_lem_273 (c y hy) u)
  obtain ⟨y', -, aux_sym_6691, aux_sym_5404⟩ := q a2
  have aux_sym_9087 := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 aux_sym_6691
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at aux_sym_9087
  exact (m _ _ (c x hx) (t x hx)).1 _ aux_sym_9087 ▸ aux_sym_5404

end aux_sym_6671.aux_sym_2962.AuxNs2466
