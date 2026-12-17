import Proofs.Matrix.MatrixDetSubmoduleEq37
import Proofs.Matrix.MatrixFinrankSubmoduleEq16

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.aux_sym_7638
open Matrix Set Complex Filter Topology aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_8411
variable {D : AuxStruct54} {y y' : aux_sym_3583 D.n ℝ} {G G' : aux_sym_5046 D.n ℂ} {u w : aux_sym_3583 D.n ℂ} {a b : ℂ}

theorem aux_eq_lem_466 (h : aux_sym_7418 y a u) : D.aux_sym_68 y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.aux_sym_905 y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem aux_eq_lem_4230 (h : aux_sym_7418 y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [AuxStruct54.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.aux_sym_905 y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem aux_eq_lem_7336 (g : L.aux_sym_10576 D.L G) (e : G *ᵥ aux_sym_135 y = aux_sym_135 y') : G * D.pm y = D.pm y' * G ∧ G * D.aux_sym_68 y = D.aux_sym_68 y' * G := by
  have a : G * D.aux_sym_905 y = D.aux_sym_905 y' * G := by rw [AuxStruct54.aux_sym_905, g, e, AuxStruct54.aux_sym_905]
  have b : G * D.aux_sym_905 y ^ 2 = D.aux_sym_905 y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [AuxStruct54.pm, AuxStruct54.aux_sym_68, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem aux_eq_lem_15060 (g : L.aux_sym_10576 D.L G) (i : G * G' = 1) (e₀ : G *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀) (e : G *ᵥ aux_sym_135 y = aux_sym_135 y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (aux_eq_lem_7336 g e).1
  have b := (aux_eq_lem_7336 g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [AuxStruct54.co, AuxStruct54.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem det_eq_lem_61 (ch : N.aux_sym_8136) (g : L.aux_sym_10576 D.L G) (e₀ : G *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀) (h : y ∈ D.X) :
    D.aux_sym_9256 G y = (G * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det := by
  have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : aux_sym_7418 D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ aux_sym_3129).2 y h).1 ▸ of_complex_lem_64 aux_sym_3129 _
  rw [AuxStruct54.aux_sym_9256, ← (aux_eq_lem_7336 g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.aux_sym_68 D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := of_complex_lem_594 aux_sym_3129 v
  simp only [AuxStruct54.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, aux_eq_lem_466 p, aux_eq_lem_466 (x.aux_sym_1028 p),
    aux_eq_lem_466 (x.aux_sym_1028 (x.aux_sym_1028 p))]
  simp [← two_mul]
theorem det_eq_lem_27 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (aux_sym_3583 D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem aux_lem_33411 {𝔱} (ρ : aux_sym_9152 D 𝔱) (g : L.aux_sym_10576 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := aux_eq_lem_8861 (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.aux_sym_9261 i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem sum_lem_186 {𝔱} (ρ : aux_sym_9152 D 𝔱) (i) : aux_sym_7418 D.y₀ (-I * ∑ j, aux_sym_5908.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • aux_sym_8411.aux_sym_5248 D.L ℂ x *ᵥ ρ.e i) ρ.aux_sym_1338
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem complex_sum_eq_lem_46 {𝔱} (ρ : aux_sym_9152 D 𝔱) (j c) : ∑ k, aux_sym_5908.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [aux_sym_5908.wt]
theorem det_eq_of_complex_lem_7 {𝔱} (ρ : aux_sym_9152 D 𝔱) (g : L.aux_sym_10576 D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := det_eq_lem_27 (G := G * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, aux_sym_5908.wt (ρ.J j) k) *
    ((∑ j, aux_sym_5908.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, aux_eq_lem_466 (sum_lem_186 ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, aux_sym_5908.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [aux_lem_33411 ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [complex_sum_eq_lem_46]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => aux_sym_5908.aux_lem_28305 fun r => z ⟨j, r⟩]; simp
  · rw [complex_sum_eq_lem_46, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℝ} {O : Set (aux_sym_3583 D.n ℂ)} (aux_sym_9003 : IsOpen O)
  (aux_sym_6212 : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem aux_sym_6847 : D.co D.y₀ D.y₀ = 0 := by rw [AuxStruct54.co, (aux_lem_27724 D.y₀).pm (by simp), mulVec_zero, smul_zero]
include aux_sym_9003 aux_sym_6212 p
theorem aux_sym_3679 (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (aux_sym_9003.mem_nhds ?_)).mono fun s m => ?_
  · exact (aux_sym_6212.le ⟨_, mem_connectedComponentIn D.mem, aux_sym_6847.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, aux_sym_2778, y2 : _ = s • u⟩ := aux_sym_6212.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y aux_sym_2778]
    exact ⟨aux_sym_2778, rfl⟩
theorem aux_sym_3308 (ho : AuxStruct23.complexContinuousNormDef_2) {F} (f : D.aux_sym_8435 F) : ∃ Λ : aux_sym_3583 D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((aux_sym_3679 aux_sym_9003 aux_sym_6212 p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, aux_sym_6847⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem of_complex_deriv_lem_5 {M : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (aux_sym_3679 aux_sym_9003 aux_sym_6212 p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have aux_sym_3389 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have aux_sym_6691 : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.aux_sym_8220 (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, aux_sym_6691, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds aux_sym_3389) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ aux_sym_6691).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ aux_sym_3389).2)
  · rw [(d i).deriv, zero_smul, ← aux_sym_6847, p _ (mem_connectedComponentIn D.mem)]
end
theorem aux_sym_5811 {T : aux_sym_6157} (o : AuxNs895 T D) (t : ℂˣ) (f : T.R) : D.aux_sym_8435 fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.aux_sym_8744 f
  choose φ b c using fun j => aux_lem_27299 o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : aux_sym_6157} (o : AuxNs895 T D) {𝔱} (ρ : aux_sym_9152 D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.aux_sym_10576 D.L (AuxNs6498.aux_decl_38 (o.mat δ)) ∧
    AuxNs6498.aux_decl_38 (o.mat δ) *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, AuxNs6498.aux_decl_38 (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.aux_sym_10576 D.L (AuxNs6498.aux_decl_38 (o.mat δ)) := Top.U.aux_sym_10518.aux_decl_221 ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, AuxNs6498.aux_decl_38 (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (AuxNs6498.aux_decl_38 (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.aux_sym_2247 (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (aux_sym_5908.complex_eq_lem_225 ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.aux_sym_1338, mulVec_sum, f]

theorem aux_lem_12728 (ch : N.aux_sym_8136) (aux_sym_1771 : AuxStruct23.auxDef_11976) (ho : AuxStruct23.complexContinuousNormDef_2) : auxDef_10400 := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 aux_sym_7414 is x aux_sym_3843 => by
  obtain ⟨-, -, -, ⟨O, aux_sym_9003, aux_sym_6212⟩, ψ, -, p⟩ := aux_sym_1771 D
  have aux_sym_3129 := b.1.1
  have B := (C.base M M0 aux_sym_7414).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := aux_sym_3843 ▸ aux_lem_7137 o x
  choose Λ hΛ using fun f => aux_sym_3308 aux_sym_9003 aux_sym_6212 p ho (aux_sym_5811 o t f)
  have aux_sym_2052 : ∀ u : aux_sym_3583 D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← aux_sym_6847, p _ aux_sym_3129]
  have aux_sym_9551 : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => aux_eq_lem_4230 (by simpa [complex_sum_eq_lem_46] using sum_lem_186 ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (aux_sym_9551 _)).unique (by
    simpa only [map_add] using (hΛ f _ (aux_sym_9551 _)).fun_add (hΛ f' _ (aux_sym_9551 _)))⟩, fun c f => (hΛ _ _ (aux_sym_9551 _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (aux_sym_9551 _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (aux_sym_9551 _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (aux_sym_9551 (i.cast o.can.2))).fun_mul (hΛ f _ (aux_sym_9551 (i.cast o.can.2)))
    simp only [aux_sym_2052, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, aux_sym_9551]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.aux_sym_7313
    obtain ⟨k, aux_sym_5270 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ aux_sym_3129)
    choose Θ hΘ using fun i => aux_sym_3308 aux_sym_9003 aux_sym_6212 p ho (B.aux_sym_5811 i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨aux_sym_3038 m w, fun i => by
        rw [w, aux_lem_7875, aux_eq_lem_5864, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine of_complex_deriv_lem_5 aux_sym_9003 aux_sym_6212 p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((aux_sym_3679 aux_sym_9003 aux_sym_6212 p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ aux_sym_3129
    simp only [aux_sym_2052, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq aux_sym_5270 (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a aux_sym_5270)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : AuxNs6498.aux_decl_38 (o.mat δ) * AuxNs6498.aux_decl_38 (o.mat δ⁻¹) = 1 := (Top.U.eq_of_matrix_lem_643 _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.aux_eq_lem_9661)
  have cg : ∀ y, AuxNs6498.aux_decl_38 (o.mat δ) *ᵥ aux_sym_135 y = aux_sym_135 (AuxNs6498.aux_sym_79 (o.mat δ) y) := fun y => ((eq_of_matrix_lem_759 _ y).trans (congrArg (· *ᵥ aux_sym_135 y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ aux_sym_3129).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (AuxNs6498.aux_sym_79 (o.mat δ) y) := fun y q => by
    obtain ⟨s', aux_sym_1323, aux_sym_1492⟩ := (o.sc y q).2 δ
    rw [aux_sym_1323, T.aux_sym_1126, smul_comm, Units.ext (aux_sym_1492.trans (by rw [s2, det_eq_lem_61 ch g e₀ q, det_eq_lem_61 ch g e₀ aux_sym_3129]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (aux_sym_9551 _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, det_eq_lem_61 ch g e₀ aux_sym_3129, ← mul_pow, det_eq_of_complex_lem_7 ρ g i hl, one_pow]
  · rw [s1 _ aux_sym_3129, show AuxNs6498.aux_sym_79 (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, aux_sym_9551])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((aux_sym_3679 aux_sym_9003 aux_sym_6212 p (aux_sym_9551 (i.cast o.can.2))).mono fun r q => ?_)
    have := p (AuxNs6498.aux_sym_79 (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [aux_eq_lem_15060 g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.eq_of_matrix_lem_643 _ _).trans ((aux_sym_5908.aux_eq_lem_4159 ρ.e fun k => show (AuxNs6498.aux_decl_38 _ * AuxNs6498.aux_decl_38 _) *ᵥ _ = (AuxNs6498.aux_decl_38 _ * AuxNs6498.aux_decl_38 _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.eq_of_matrix_lem_643 _ _).symm)
end aux_sym_6671.AuxNs64.aux_sym_7638
