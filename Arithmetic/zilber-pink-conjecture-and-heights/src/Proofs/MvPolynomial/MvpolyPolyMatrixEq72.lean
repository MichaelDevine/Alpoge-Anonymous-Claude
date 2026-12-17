import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.Matrix.MatrixSubmoduleLinearMap117
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Matrix.MatrixDetLinearMapEq20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
namespace aux_sym_779
open aux_sym_6671.aux_sym_8411 Filter Topology
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {ξ v : aux_sym_3583 D.n ℂ} {a : ℂ}

theorem complex_eq_lem_19 (h : aux_sym_7418 y a v) : D.aux_sym_68 y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem aux_eq_lem_10497 (h : aux_sym_7418 y I v) : D.aux_sym_68 y *ᵥ v = v := by
  rw [complex_eq_lem_19 h, I_mul_I]; module
theorem aux_lem_4386 (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : aux_sym_7418 y (-I) ξ := h ▸ of_complex_lem_64 hy ξ
theorem complex_eq_lem_584 (h : aux_sym_7418 y (-I) ξ) (aux_sym_6589 : aux_sym_7418 y I v) : D.aux_sym_68 y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.aux_sym_68 y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.aux_sym_1028 aux_sym_6589
  have h2 := h.aux_sym_1028 h1
  have e : D.aux_sym_68 y + D.pm y = -(D.aux_sym_905 y * D.aux_sym_905 y) := by rw [AuxStruct54.aux_sym_68, AuxStruct54.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [complex_eq_lem_11, mulVec_add, mulVec_add, mulVec_smul, aux_eq_lem_10497 aux_sym_6589, complex_eq_lem_19 h1, complex_eq_lem_19 h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, complex_eq_lem_11]
    unfold aux_sym_7418 at aux_sym_6589 h1 h2
    simp only [mulVec_add, mulVec_smul, aux_sym_6589, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, aux_sym_7418 y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := aux_lem_4386 hy h
  refine eq_zero_of_mulVec_eq_zero (L.det_ne_zero_lem_7 (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.aux_sym_905 y *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ξ) := fun u => by
    rw [AuxStruct54.aux_sym_905, L.aux_eq_lem_8861, show ad D.L ℂ (aux_sym_135 y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.aux_sym_68 y *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ξ = u ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ξ := by
    rw [AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.aux_sym_905 y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.aux_sym_68 y *ᵥ u)
  rw [a1, AuxStruct54.aux_sym_905, L.aux_eq_lem_10312, neg_dotProduct, L.aux_eq_lem_8861, neg_neg, L.aux_eq_lem_10312, z _ (of_complex_lem_594 hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem aux_sym_110 (aux_sym_1524 : N.auxDef_11238) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.aux_sym_1065 ξ x y) :
    (∀ v, aux_sym_7418 x I v → aux_sym_7418 y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, aux_sym_7418 y I u → aux_sym_7418 x I (D.e2 (-ξ) *ᵥ u) := by
  have w := aux_lem_4386 hx h
  have ww : aux_sym_7418 y I (aux_sym_135 y - D.e2 ξ *ᵥ aux_sym_135 x) := t.2 ▸ of_complex_lem_594 t.1 _
  have c : D.e2 ξ * D.aux_sym_905 x = (D.aux_sym_905 y - ad D.L ℂ (aux_sym_135 y - D.e2 ξ *ᵥ aux_sym_135 x)) * D.e2 ξ := by
    rw [aux_sym_6328, AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, sub_sub_cancel]
    exact ((aux_sym_1524 D).1 ξ (((aux_sym_1524 D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v aux_sym_6589 => ?_, fun u hu => ?_⟩
  · refine aux_sym_298.aux_sym_9507.aux_sym_5336 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ (aux_sym_135 y - D.e2 ξ *ᵥ aux_sym_135 x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, aux_sym_8728 t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.aux_sym_905 x *ᵥ v = I • v from aux_sym_6589, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := aux_sym_7418.aux_sym_256 t.1 2 (ww.aux_sym_1028 hu) (by push_cast; ring) (by norm_num)
    have : D.aux_sym_905 x * D.e2 (-ξ) = D.e2 (-ξ) * (D.aux_sym_905 y - ad D.L ℂ (aux_sym_135 y - D.e2 ξ *ᵥ aux_sym_135 x)) := by
      rw [← one_mul (D.aux_sym_905 x), ← (aux_eq_lem_2314 hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (aux_eq_lem_2314 hx w).2, mul_one]
    rw [aux_sym_7418, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem of_complex_lem_604 {Q : aux_sym_5046 D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.aux_sym_68 y) * Q = 0) (u : aux_sym_3583 D.n ℂ) : aux_sym_7418 y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact of_complex_lem_594 hy _
theorem of_complex_lem_518 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → aux_sym_3583 D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [AuxStruct54.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem aux_mem_lem_687 (D : AuxStruct54) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem aux_lem_11905 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (c : aux_sym_298.AuxStruct68 D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (aux_sym_6589 : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := aux_mem_lem_687 D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have aux_sym_2072 : ∀ u, N.AuxNs120 D (D.e2 (c.B *ᵥ u)) := fun u => (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.complexDef_122 D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := aux_sym_6407 D x hx _ (c.bij.1 v aux_sym_6589).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    of_complex_lem_518 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : aux_sym_5046 D.n ℂ) := by
    rw [sub_self, mulVec_zero, AuxStruct54.e2, aux_eq_zero_lem_300]; simp
  have aux_sym_1771 := g.continuousAt.tendsto
  rw [g1] at aux_sym_1771
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [aux_sym_1771.eventually (e _ univ_mem), c.op.1.mem_nhds aux_sym_6589] with u h hu
  obtain ⟨z, -, t, r⟩ := h (aux_sym_2072 _)
  have t' := ((((aux_sym_1524 D).2.2 _ h0).2.2.2 _ _ (aux_sym_2072 v) (tr v aux_sym_6589)).2.1 _ z (aux_sym_2072 (u - v))).1 t
  rw [← aux_eq_lem_10759 h0 (aux_lem_4386 h0 (pm _)) (aux_lem_4386 h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((aux_sym_1524 D).2.2 _ h0).2.2.2 _ _ (aux_sym_2072 u) (tr u hu)).1 z t']
  exact r.symm

theorem aux_sym_3953 (aux_sym_10256 : F.aux_sym_3740) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) : G.complexAnalyticDef_7 := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := aux_sym_10256 D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : aux_sym_7418 x (-I) s.1 := hu ▸ of_complex_lem_64 o.1 u
    rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.aux_sym_5355 U x)) × Option (Fin (D.aux_sym_5355 U x)) → aux_sym_5046 D.n ℂ := fun a => a.1.elim (a.2.elim (D.aux_sym_68 x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.aux_sym_68 x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.aux_sym_68 x)
  have eq : ∀ z, G.aux_sym_10135 q z = D.e2 (b.equivFun.symm z).1 * D.aux_sym_68 x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, AuxStruct54.e2, L.sum_eq_of_finset_lem_161, sq, Finset.sum_mul_sum]
    simp only [G.aux_sym_10135, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, aux_sym_8511, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v aux_sym_6589 => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (aux_lem_11905 ch aux_sym_1524 aux_sym_6407 c o.1 aux_sym_6589),
      of_complex_lem_518 (aux_lem_11905 ch aux_sym_1524 aux_sym_6407 c o.1 aux_sym_6589).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v aux_sym_6589 => by
      have k := (aux_sym_110 aux_sym_1524 o.1 p t).2 _ (of_complex_lem_604 hy h.1 v)
      rw [← mulVec_mulVec, aux_eq_lem_10497 aux_sym_6589, mulVec_mulVec, ← aux_eq_lem_10759 o.1 (aux_lem_4386 o.1 p).aux_sym_191 (aux_lem_4386 o.1 (pm s))] at k
      rw [← (complex_eq_lem_584 (aux_lem_4386 o.1 p2) aux_sym_6589).2, sub_mulVec, sub_mulVec, one_mulVec, aux_eq_lem_10497 k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, aux_eq_lem_10497 ((aux_sym_110 aux_sym_1524 o.1 p t).1 _ (of_complex_lem_594 o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10497 ((aux_sym_110 aux_sym_1524 o.1 p t).2 _ (of_complex_lem_594 hy u)), mulVec_mulVec,
        (aux_eq_lem_2314 o.1 (aux_lem_4386 o.1 p)).2, one_mulVec]

theorem mvpoly_complex_eq_of_linear_map_lem {n : ℕ} (f : aux_sym_5046 n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : aux_sym_5046 n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem aux_sym_866 (tb : aux_sym_9078.aux_sym_2976) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) : G.complexDistDef := by
  intro D y Q a ar ho cl rk
  have h0 := aux_mem_lem_687 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : aux_sym_5046 D.n ℂ → aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 D.n ℂ × aux_sym_3583 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.aux_sym_68 D.y₀ * A) ∘ₗ aux_sym_5248 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.aux_sym_68 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v aux_sym_6589 => ?_
    rw [← (complex_eq_lem_584 (aux_lem_4386 h0 (k 0 z0).1) aux_sym_6589).1, ← aux_eq_lem_10497 ((aux_sym_110 aux_sym_1524 h0 (k 0 z0).1 (k 0 z0).2.1).1 v aux_sym_6589), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.aux_sym_68 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => mvpoly_complex_eq_of_linear_map_lem (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.aux_sym_68 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => mvpoly_complex_eq_of_linear_map_lem (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.aux_sym_68 D.y₀ - D.pm D.y₀)) 0
  have aux_sym_8077 : ∀ t, (eval (aux_sym_6188 Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, aux_sym_8077, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := aux_lem_4386 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.aux_sym_68 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := complex_eq_lem_584 w ((aux_sym_110 aux_sym_1524 h0 (k t ht).1 (k t ht).2.1).2 _ (of_complex_lem_604 (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (aux_eq_lem_2314 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (aux_sym_6188 Q t) ∘ r = (eval (aux_sym_6188 Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [aux_sym_8077, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have aux_sym_7858 := (eval (aux_sym_6188 Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at aux_sym_7858
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, aux_sym_7858]
    exact sub_self _
end aux_sym_779

end aux_sym_6671
