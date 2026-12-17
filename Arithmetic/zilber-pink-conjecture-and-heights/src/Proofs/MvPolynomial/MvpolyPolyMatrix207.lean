import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero17
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe11
import Proofs.Convex.ConvexMvpolyPoly10

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MvpolyPolyNs25
open Matrix Complex Filter Topology Set AuxNs5424
open aux_sym_10665.P (aux_sym_4150 aux_sym_10006)
open aux_sym_9078 (aux_sym_5591)
open MvPolynomial (eval)
variable {D : AuxStruct54} {K : AuxStruct76 D} {k r j : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f : aux_sym_6710 D} {p q : aux_sym_3583 D.n ℝ} {O U : Set (aux_sym_3583 D.n ℝ)}
  {ι : Type} {𝓕 : Filter ι} {F : ι → aux_sym_6710 D}

theorem ring_hom_complex_lem_8 (z : ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => σ z) aux_sym_10648 (𝓝 z) := by
  exact tendsto_inf_right (tendsto_iInf' z tendsto_comap)
theorem of_complex_lem_664 (M : aux_sym_5046 r ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => M.map σ) aux_sym_10648 (𝓝 M) := by
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ring_hom_complex_lem_8 _
theorem aux_sym_8370 {q : Polynomial ℂ} (m : q.Monic) {z : ℂ} (h : q.IsRoot z) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ i < q.natDegree, ‖q.coeff i‖ ≤ C) :
    ‖z‖ ≤ C + 1 := by
  lift C to NNReal using c0
  have := h.norm_lt_cauchyBound m.ne_zero
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  exact_mod_cast this.le.trans (add_le_add (Finset.sup_le (a := C) fun i k => b i (Finset.mem_range.1 k)) le_rfl)
theorem aux_sym_7230 (h : TendstoUniformlyOn F f 𝓕 O) (o : O ∈ 𝓝[D.X] q) (c : ContinuousWithinAt f D.X q) {κ : Type} {𝓖 : Filter κ}
    {a : κ → ι} {x : κ → aux_sym_3583 D.n ℝ} (ha : Tendsto a 𝓖 𝓕) (hx : Tendsto x 𝓖 (𝓝[D.X] q)) :
    Tendsto (fun t => F (a t) (x t)) 𝓖 (𝓝 (f q)) := by
  exact TendstoUniformlyOn.tendsto_comp (F := fun t => F (a t)) (s := O ∩ D.X)
    (fun u hu => ha.eventually (h.mono inter_subset_left u hu)) (c.mono inter_subset_right)
    ((nhdsWithin_inter_of_mem o).symm ▸ hx)
theorem complex_analytic_lem_47 {v} (aux_sym_6589 : v ∈ K.Ω) (h : complexEventuallyNhdsDef_25 D f (K.pt v)) : AnalyticAt ℂ (fun v => f (K.pt v)) v := by
  have := (Ab.aux_sym_9192 K.toAuxStruct68 (K.bij.1 v aux_sym_6589).1).1 h
  rwa [(K.bij.1 v aux_sym_6589).2] at this
theorem aux_lem_32113 (aux_sym_3879 : complexEventuallyNhdsDef_30) (K : AuxStruct76 D) (o : AuxNs231 D U) (u : IsPreconnected U) (h : ∀ x ∈ U, complexEventuallyNhdsDef_25 D f x) {C : ℝ}
    (b : ∀ᶠ i in 𝓕, ∀ x ∈ U, complexEventuallyNhdsDef_25 D (F i) x ∧ ‖F i x‖ ≤ C) (hp : p ∈ U) (m : O ∈ 𝓝[D.X] p) (t : TendstoUniformlyOn F f 𝓕 O)
    (hq : q ∈ U) {x : ι → aux_sym_3583 D.n ℝ} (hx : Tendsto x 𝓕 (𝓝[D.X] q)) : Tendsto (fun i => F i (x i)) 𝓕 (𝓝 (f q)) := by
  have e : K.cd '' U = K.Ω ∩ K.pt ⁻¹' U := Subset.antisymm (image_subset_iff.2 fun y a => ⟨(K.bij.2 y (o y a).1).1,
    show K.pt _ ∈ U by rwa [(K.bij.2 y (o y a).1).2.1]⟩) fun v a => ⟨_, a.2, (K.bij.1 v a.1).2⟩
  have op : IsOpen (K.cd '' U) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y a => e.symm ▸ inter_mem
    (K.op.1.mem_nhds (K.bij.2 y (o y a).1).1) (Ab.tendsto_nhds_lem_177 K.toAuxStruct68 (o y a).1 (o y a).2))
  have aux_sym_5420 : ∀ g : aux_sym_6710 D, (∀ x ∈ U, complexEventuallyNhdsDef_25 D g x) → AnalyticOnNhd ℂ (fun v => g (K.pt v)) (K.cd '' U) := fun g a v m =>
    complex_analytic_lem_47 (e.le m).1 (a _ (e.le m).2)
  have := (aux_sym_3879 _ _ 𝓕 _ (fun i v => F i (K.pt v)) _ C op (u.image _ (K.aux_sym_5420.2.mono fun y a => (o y a).1)) (aux_sym_5420 f h)
    (b.mono fun i a => ⟨aux_sym_5420 _ fun y m => (a y m).1, fun v m => (a _ (e.le m).2).2⟩) _ ⟨p, hp, rfl⟩ _
    (Ab.tendsto_nhds_lem_177 K.toAuxStruct68 (o p hp).1 m) (t.comp _)).tendsto_comp (aux_sym_5420 f h _ ⟨q, hq, rfl⟩).continuousAt.continuousWithinAt ⟨q, hq, rfl⟩
    (g := fun i => K.cd (x i)) (op.nhdsWithin_eq ⟨q, hq, rfl⟩ ▸ (K.aux_sym_5420.2 q (o q hq).1).tendsto.comp hx)
  rw [(K.bij.2 q (o q hq).1).2.1] at this
  exact this.congr' ((hx.eventually self_mem_nhdsWithin).mono fun i a => congrArg _ (K.bij.2 _ a).2.1)
theorem aux_sym_3836 (h : ∀ x ∈ D.X, complexEventuallyNhdsDef_25 D f x) (b : ∀ᶠ i in 𝓕, ∀ x ∈ O, complexEventuallyNhdsDef_25 D (F i) x) (t : TendstoUniformlyOn F f 𝓕 O) :
    aux_sym_8690 𝓕 (Metric.ball 1 1 ×ˢ (K.Ω ∩ K.pt ⁻¹' O)) (fun i => K.hat 1 (F i)) (K.hat 1 f) := by
  have aux_sym_5420 : ∀ (g : aux_sym_6710 D) (a : ℂ × _), a.2 ∈ K.Ω → complexEventuallyNhdsDef_25 D g (K.pt a.2) → AnalyticAt ℂ (K.hat 1 g) a := fun g a m o =>
    (analyticAt_fst.pow 1).mul ((complex_analytic_lem_47 m o).comp analyticAt_snd)
  refine ⟨fun a m => aux_sym_5420 _ a m.2.1 (h _ (K.bij.1 _ m.2.1).1), b.mono fun i e a m => aux_sym_5420 _ a m.2.1 (e _ m.2.2),
    Metric.tendstoUniformlyOn_iff.2 fun ε e => (Metric.tendstoUniformlyOn_iff.1 t _ (half_pos e)).mono fun i s a m => ?_⟩
  have a1 := norm_lt_of_mem_ball m.1
  have a2 := s _ m.2.2
  rw [dist_eq_norm] at a2
  rw [norm_one] at a1
  rw [dist_eq_norm, AuxStruct76.hat, AuxStruct76.hat, ← mul_sub, norm_mul, pow_one]
  exact (mul_lt_mul'' a1 a2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
theorem of_complex_norm_lem_15 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {O : Set E} {Φ' : ι → E → Fin r → ℂ} {Φ : E → Fin r → ℂ}
    (h : ∀ a, aux_sym_8690 𝓕 O (fun i x => Φ' i x a) fun x => Φ x a) : aux_sym_8690 𝓕 O Φ' Φ := by
  exact ⟨fun x m => analyticAt_pi_iff.2 fun a => (h a).1 x m, (eventually_all.2 fun a => (h a).2.1).mono fun i e x m =>
    analyticAt_pi_iff.2 fun a => e a x m, Metric.tendstoUniformlyOn_iff.2 fun ε e => (eventually_all.2 fun a =>
      Metric.tendstoUniformlyOn_iff.1 (h a).2.2 ε e).mono fun i s x m => (dist_pi_lt_iff e).2 fun a => s a x m⟩
def aux_sym_7106 (c : (ℂ ≃+* ℂ) → aux_sym_8668 D) (q : aux_sym_3583 D.n ℝ) : Prop :=
  (∀ᶠ σ in aux_sym_10648, (c σ).σ = σ ∧ (c σ).y = q ∧ (c σ).y' = q ∧ (c σ).s = 1) ∧ Tendsto (fun σ => (c σ).h) aux_sym_10648 (𝓝 1)

variable (cn : aux_sym_10665.auxDef_10560) (aux_sym_7353 : mvpolyTraceRingHomDef) (it : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (aux_sym_10261 : matrixNhdsIUnionDef) (aux_sym_6691 : matrixCompactNormDef) (B : AuxStruct50 3 k θ)
include aux_sym_7353
theorem aux_sym_3679 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (K : AuxStruct76 D) (hp : p ∈ D.X) (a : ∀ i, IsAlgebraic ℚ (p i)) (hq : q ∈ D.X) : ∃ c, aux_sym_7106 c q := by
  obtain ⟨t, t', -⟩ := ((ch D).1 p hp).2 q hq
  replace t := (aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 p hp).2.1 _ t)
  have c : ∀ σ : ℂ ≃+* ℂ, (∀ z, IsAlgebraic ℚ z → σ z = z) → ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.h = 1 := fun σ h =>
    ⟨⟨σ, p, p, 1, 1, hp, hp, ⟨by simp, by simp⟩, one_ne_zero, by
      have i := h I ⟨.X ^ 2 + 1, (Polynomial.monic_X_pow_add (by simp)).ne_zero, by simp⟩
      have y : ∀ l, σ (p l) = p l := fun l => h _ (a l).algebraMap
      rw [show (D.aux_sym_68 p).map σ = D.aux_sym_68 p from Matrix.ext fun _ _ => by
        simp [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_905, ad, aux_sym_135, sq, mul_apply, Matrix.sum_apply, i, y, map_ofNat], mul_one, one_mul, aux_sym_10665.P.aux_eq_lem_9013 hp]⟩,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, -⟩ := (aux_sym_7353 D K (c (.refl ℂ) fun _ _ => rfl).choose).2.2.2.2.2.2.2.2.2 _ t p hp q t'
  obtain ⟨l, l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, -⟩ := (aux_sym_7353 D K m).2.2.2.2.2.2.1
  have : Nonempty (aux_sym_8668 D) := ⟨m⟩
  choose! e he using fun (σ : ℂ ≃+* ℂ) (h : ∀ z, IsAlgebraic ℚ z → σ z = z) => show ∃ e : aux_sym_8668 D,
      (e.σ = σ ∧ e.y = q ∧ e.y' = q ∧ e.s = 1) ∧ m.h * m.h⁻¹.map σ = e.h by
    obtain ⟨c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := c σ h
    obtain ⟨d, d1, d2, d3, aux_sym_5663, -⟩ := (aux_sym_7353 D K l).2.2.2.2.2.2.2.1 c (by rw [c2, aux_sym_2187, aux_sym_1112])
    obtain ⟨a, a1, a2, a3, aux_sym_6438, -⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.1 m (by rw [aux_sym_1112, d3, aux_sym_10146])
    obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, -⟩ := (aux_sym_7353 D K a).2.2.2.2.2.1 _ (inv_ne_zero a.ok.2.2.2.1)
    exact ⟨e, ⟨by rw [e1, a1, d1, l1, m1, c1]; rfl, by rw [e2, a2, d2, aux_sym_1247, aux_sym_9946], by rw [aux_sym_7858, a3, aux_sym_9946],
      aux_sym_6595.trans (mul_inv_cancel₀ a.ok.2.2.2.1)⟩, by rw [aux_sym_755, aux_sym_6438, aux_sym_5663, aux_sym_3490, aux_sym_10046, c1, m1, one_mul]; rfl⟩
  have g : ∀ᶠ σ in aux_sym_10648, ∀ z, IsAlgebraic ℚ z → σ z = z := mem_inf_of_left (mem_principal_self _)
  exact ⟨e, g.mono fun σ h => (he σ h).1, mul_nonsing_inv _ m.ok.2.2.1.1 ▸
    ((of_complex_lem_664 _).const_mul m.h).congr' (g.mono fun σ h => (he σ h).2)⟩
include B
include rk in
theorem aux_sym_4440 (h : aux_sym_9784 D (k * j) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ σ in aux_sym_10648, ∀ x d θ' f', aux_sym_6738 K k θ θ' σ x d → K.J d (k * j) f f' →
    ‖f' x‖ ≤ C * ‖θ' x‖ ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, aux_sym_1403, e⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ aux_sym_4150
  replace e := fun s x hx => ((e s x hx).2 ()).1
  replace aux_sym_1403 := aux_sym_1403 ()
  generalize R () = R at e aux_sym_1403
  refine ⟨∑ i ∈ Finset.range R.natDegree, ∑ m ∈ (R.coeff i).support, ‖(R.coeff i).coeff m‖ + 1 + 1, by positivity,
    ((tendsto_finsetSum (Finset.range R.natDegree) fun i _ => tendsto_finsetSum (R.coeff i).support fun m _ =>
      (ring_hom_complex_lem_8 ((R.coeff i).coeff m)).norm).eventually_le_const (lt_add_one _)).mono ?_⟩
  rintro _ le _ d θ' f' ⟨rfl, rfl, u⟩ v
  obtain ⟨_, b, -⟩ := B.1
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  have a := fun i => ((aux_sym_7353 D K d).2.2.2.1 _ _ _ (u i)).2.2.1
  have n : 0 < ‖θ' d.y'‖ := norm_pos_iff.2 fun z => b.model.ne _ d.ok.1 (funext fun i => (map_eq_zero d.σ).1
    ((a i).trans (mul_eq_zero_of_right _ (congrFun z i))))
  obtain ⟨t, ht⟩ := d.σ.surjective ((‖θ' d.y'‖⁻¹ : ℝ) / d.s ^ k)
  have := aux_sym_8370 ((aux_sym_1403.map _).map (d.σ : ℂ →+* ℂ)) (Polynomial.IsRoot.map (e t _ d.ok.1)) (le_trans (by positivity) le) fun i hi => by
    rw [(aux_sym_1403.map _).natDegree_map, aux_sym_1403.natDegree_map] at hi
    rw [Polynomial.coeff_map, Polynomial.coeff_map, MvPolynomial.eval_eq, map_sum]
    refine ((norm_sum_le_of_le _ fun m _ => ?_).trans (Finset.single_le_sum (f := fun i => ∑ m ∈ (R.coeff i).support,
      ‖d.σ ((R.coeff i).coeff m)‖) (fun _ _ => by positivity) (Finset.mem_range.2 hi))).trans le
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_)
    rw [map_pow, norm_pow, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, ht, a, ← mul_assoc, div_mul_cancel₀ _ s0,
      norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) ((inv_mul_le_one₀ n).2 (norm_le_pi_norm _ l))
  rwa [map_mul, map_pow, RingHom.coe_coe, ht, ((aux_sym_7353 D K d).2.2.2.1 _ _ _ v).2.2.1, pow_mul, ← mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ s0, norm_mul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow,
    inv_mul_le_iff₀' (pow_pos n j)] at this
include it
theorem aux_decl_68 (aux_sym_4369 : auxDef_8522) (mt : mvpolyFinrankComplexDef) (hq : q ∈ D.X) (o : O ∈ 𝓝[D.X] q) {φ ψ : (ℂ ≃+* ℂ) → aux_sym_3583 D.n ℝ → Fin r → ℂ}
    (t : ∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) aux_sym_10648 O ∧ TendstoUniformlyOn (fun σ x => ψ σ x i) (θ · i) aux_sym_10648 O)
    (g : ∀ᶠ σ in aux_sym_10648, AuxNs149 K k θ (φ σ) O σ ∧ AuxNs149 K k θ (ψ σ) O σ) :
    (∃ x, Tendsto x aux_sym_10648 (𝓝[D.X] q) ∧ ∀ᶠ σ in aux_sym_10648, aux_sym_5591 (φ σ (x σ)) (ψ σ q)) ∧
      ∃ O' ∈ 𝓝[D.X] q, ∀ᶠ σ in aux_sym_10648, ∀ x ∈ O', ∀ x' ∈ O', aux_sym_5591 (φ σ x) (φ σ x') → x = x' := by
  obtain ⟨I, inj, e⟩ := aux_sym_4369 D K k r θ B q hq
  have h := fun i => (it D _).1.1 (B.2.2.1 i).1.1
  have c1 := fun i => aux_sym_3836 (K := K) (h i) (g.mono fun σ a => a.1.aux_sym_5811 aux_sym_7353 i) (t i).1
  have c2 := fun i => aux_sym_3836 (K := K) (h i) (g.mono fun σ a => a.2.aux_sym_5811 aux_sym_7353 i) (t i).2
  have pc := fun x m => (K.bij.2 x m).2.1
  have aux_sym_6077 := (K.aux_sym_5420.2 q hq).tendsto
  obtain ⟨⟨O', o', aux_sym_9412⟩, m⟩ := mt _ _ _ aux_sym_10648 _ _ (prod_mem_nhds (Metric.ball_mem_nhds 1 one_pos) (inter_mem (K.op.1.mem_nhds
    (K.bij.2 q hq).1) (Ab.tendsto_nhds_lem_177 K.toAuxStruct68 hq o))) _ _ (by simp [add_comm]) inj (of_complex_norm_lem_15 fun a => c1 (I a))
  obtain ⟨x, x1, -, aux_sym_9368⟩ := m _ (of_complex_norm_lem_15 fun a => c2 (I a))
  refine ⟨⟨_, (Ab.tendsto_nhds_lem_177 K.toAuxStruct68 hq).comp x1.snd_nhds, ((x1.fst_nhds.eventually_ne one_ne_zero).and (eventually_all.2 fun i =>
    show ∀ᶠ σ in aux_sym_10648, K.hat 1 (φ σ · i) (x σ) = K.hat 1 (ψ σ · i) (1, K.cd q) from ?_)).mono fun σ a =>
      ⟨_, a.1, funext fun i => by simpa [AuxStruct76.hat, pc q hq] using (a.2 i).symm⟩⟩, ?_⟩
  · obtain ⟨j, P, p1, p2, y, hy, aux_sym_838⟩ := e i
    have w : ∀ (χ : aux_sym_3583 D.n ℝ → Fin r → ℂ) a, (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l => K.hat 1 (χ · (I l)) a) =
        a.1 ^ 1 • fun b => χ (K.pt a.2) (b.elim i I) := fun χ a => funext fun b => by cases b <;> rfl
    have z : ∀ σ χ a, AuxNs149 K k θ χ O σ → K.pt a.2 ∈ O → eval (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l =>
        K.hat 1 (χ · (I l)) a) (P.map (σ : ℂ →+* ℂ)) = 0 := fun σ χ a u m => by
      obtain ⟨d, rfl, v, v'⟩ := u _ m
      have := ((aux_sym_7353 D K d).2.2.2.1 _ _ _ ((aux_sym_7353 D K d).2.2.2.2.1 _ _ _ (fun y b => θ y (b.elim i I)) (fun y b => χ y (b.elim i I)) P
        (fun b => v' _) p1)).2.2.1
      simp only [p2 _ d.ok.1, map_zero, v] at this
      rw [w, aux_sym_2832.aux_sym_5475.aux_lem_5346 (p1.map _), (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ d.ok.2.2.2.1), mul_zero]
    refine aux_sym_9368 _ _ _ P (fun σ => P.map (σ : ℂ →+* ℂ)) (c1 i) (c2 i) (fun σ => MvPolynomial.support_map_subset _ _)
      (fun m => by simp only [MvPolynomial.coeff_map]; exact ring_hom_complex_lem_8 _)
      (g.mono fun σ a b m => ⟨z σ _ b a.1 m.2.2, z σ _ b a.2 m.2.2⟩) fun n => aux_sym_838 ?_
    generalize MvPolynomial.pderiv none P = Q at n
    have mm : (fun y => eval (fun b => θ y (b.elim i I)) Q) ∈ aux_sym_10006 D := by
      clear n
      induction Q using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.eval_C]; exact (aux_sym_10006 D).algebraMap_mem a
      | add a b u v => simp only [map_add]; exact add_mem u v
      | mul_X a b u => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem u (B.2.2.1 (b.elim i I)).1
    exact (it D _).2.2 0 _ aux_lem_29820 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 mm.1 x m, 0, analyticAt_const,
      .of_forall fun _ => rfl⟩) q hq ((((tendsto_const_nhds.prodMk_nhds aux_sym_6077).eventually n).and self_mem_nhdsWithin).mono
        fun x a => by simpa [w, pc x a.2] using a.1) hy
  obtain ⟨_, b, -⟩ := B.1
  obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hq)
  have s1 : Tendsto (fun a => a.2.1) (aux_sym_10648 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_fst.comp tendsto_snd
  have s2 : Tendsto (fun a => a.2.2) (aux_sym_10648 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_snd.comp tendsto_snd
  have aux_sym_7167 := aux_sym_7230 (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s1
  have aux_sym_4350 := (aux_sym_7230 (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s2).div aux_sym_7167 n
  rw [div_self n] at aux_sym_4350
  obtain ⟨_, u1, _, aux_sym_8753, aux_sym_10939⟩ := eventually_prod_iff.1 ((aux_sym_7167.eventually_ne n).and (((aux_sym_4350.prodMk_nhds (aux_sym_6077.comp s1)).eventually o').and
    ((tendsto_const_nhds.prodMk_nhds (aux_sym_6077.comp s2)).eventually o')))
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := mem_prod_self_iff.1 aux_sym_8753
  refine ⟨_, inter_mem aux_sym_3055 self_mem_nhdsWithin, (u1.and aux_sym_9412).mono fun σ a x m x' m' ⟨s, _, e⟩ => ?_⟩
  obtain ⟨v1, v2, v3⟩ := aux_sym_10939 a.1 (aux_sym_2416 (mk_mem_prod m.1 m'.1))
  rw [← pc x m.2, ← pc x' m'.2]
  exact congrArg (K.pt ·.2) (a.2 v2 v3 (funext fun l => by
    simp [AuxStruct76.hat, pc x m.2, pc x' m'.2, e, mul_div_cancel_right₀ s v1]))
include cn aux_sym_10261 aux_sym_6691
theorem aux_decl_367 (aux_sym_4960 : auxDef_11178) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (sp : auxDef_11956) (hq : q ∈ D.X) {c} (h : aux_sym_7106 c q) : ∃ (ρ C : ℝ) (m : ℕ) (G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ)
    (φ : (ℂ ≃+* ℂ) → aux_sym_3583 D.n ℝ → Fin r → ℂ) (G' : (ℂ ≃+* ℂ) → aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ), D.n < ρ ∧
    (∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) aux_sym_10648 (aux_sym_3452 D q ρ)) ∧ (∀ y ∈ aux_sym_3452 D q ρ, (G y).det ≠ 0 ∧
      ∀ x, Tendsto x aux_sym_10648 (𝓝[D.X] y) → Tendsto (fun σ => G' σ (x σ)) aux_sym_10648 (𝓝 (G y))) ∧ ∀ᶠ σ in aux_sym_10648, K.aux_sym_733 (c σ) k θ (φ σ) ∧
    AuxNs149 K k θ (φ σ) (aux_sym_3452 D q ρ) σ ∧ ∀ x ∈ aux_sym_3452 D q ρ, ‖φ σ x‖ ≤ C ∧ ∀ y ∈ D.X, aux_sym_5591 (φ σ x) (σ ∘ θ y) → ∃ d : aux_sym_8668 D, d.σ = σ ∧
      d.y = y ∧ d.y' = x ∧ K.aux_sym_733 d k θ (φ σ) ∧ d.h * (G y).map σ = d.s ^ (k * m) • ((c σ).h * G' σ x) ∧
        K.lam d ^ k = K.lam (c σ) ^ k := by
  obtain ⟨⟨_, -, g2, aux_sym_8244⟩, -⟩ := aux_sym_4960 D K _ _ _ B
  obtain ⟨⟨m, G⟩, g, aux_sym_6713⟩ := aux_sym_8244 q hq
  replace g : AuxNs223 D (k * m) G := g2 _ g
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨T, hT, t0⟩ := b.model.aux_sym_4076 q hq
  choose O o φ h_step_7997 h_step_48764 using fun i => (aux_sym_3724 D K k (θ · i) q hq (by
    simpa only [mul_one] using (pf D K _ _ _ B q hq 1).1 (θ · i) (by rw [mul_one]; exact aux_sym_5170 cn B i))).2.2 c h.1 h.2
  choose O' o' G' h_step_37974 h_step_44019 using fun a l => (aux_sym_3724 D K _ _ q hq ((pf D K _ _ _ B q hq m).2 G g a l)).2.2 c h.1 h.2
  have aux_sym_1771 : ∀ f ∈ D.aux_sym_4913, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  have aux_sym_7167 : Tendsto (fun a i => φ i a.1 a.2) (aux_sym_10648 ×ˢ 𝓝[D.X] q) (𝓝 (θ q)) := tendsto_pi_nhds.2 fun i =>
    aux_sym_7230 (h_step_48764 i) (o i) (aux_sym_1771 _ (b.aux_sym_5811 i) q hq) tendsto_fst tendsto_snd
  have aux_sym_4350 : Tendsto (fun a => (of fun i l => G' i l a.1 a.2)) (aux_sym_10648 ×ˢ 𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun l => aux_sym_7230 (h_step_44019 i l) (o' i l) (aux_sym_1771 _ (g.1 i l) q hq) tendsto_fst tendsto_snd
  have aux_sym_725 : Tendsto G (𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => aux_sym_1771 _ (g.1 i l) q hq
  have d0 : ∀ᶠ M in 𝓝 (G q), M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne aux_sym_6713
  obtain ⟨_, u1, _, aux_sym_8753, aux_sym_10939⟩ := eventually_prod_iff.1 ((aux_sym_4350.eventually d0).and ((aux_sym_7167.eventually_ne (b.model.ne q hq)).and
    (((tendsto_finsetProd T fun i _ => tendsto_pi_nhds.1 aux_sym_7167 i).eventually_ne t0).and
      (aux_sym_7167.norm.eventually_le_const (lt_add_one _)))))
  obtain ⟨ρ, -, n, -, s, -⟩ := (aux_sym_10261 D q hq).2.2.2 _ ((aux_sym_8753.and (aux_sym_725.eventually d0)).and ((eventually_all.2 o).and
    (eventually_all.2 fun i => eventually_all.2 (o' i))))
  obtain ⟨op, p0, -⟩ := aux_sym_6691 D q hq ρ
  refine ⟨ρ, ‖θ q‖ + 1, m, G, fun σ x i => φ i σ x, fun σ x => of fun i l => G' i l σ x, n,
    fun i => (h_step_48764 i).mono fun x a => (s a).2.1 i, fun y a => ⟨(s a).1.2, fun x t => tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun l => aux_sym_7230 ((h_step_44019 i l).mono fun x a => (s a).2.2 i l) (op y a).2 (aux_sym_1771 _ (g.1 i l) y a.1) tendsto_id t⟩,
    ((h.1.and u1).and ((eventually_all.2 h_step_7997).and (eventually_all.2 fun i => eventually_all.2 (h_step_37974 i)))).mono
      fun σ ⟨⟨a, a'⟩, e, e'⟩ => ?_⟩
  have := sp D K _ _ _ B (c σ) (fun x i => φ i σ x) m G (fun x => of fun i l => G' i l σ x) _ g (fun i => (e i).1)
    (fun i l => (e' i l).1) op (inter_self (aux_sym_3452 D q ρ) ▸ (aux_sym_10261 D q hq).2.2.1 q hq ρ) (a.2.2.1.symm ▸ (p0 n).1)
    fun x u => ⟨fun i => (e i).2 x ((s u).2.1 i), fun i l => (e' i l).2 x ((s u).2.2 i l)⟩
  rw [a.1] at this
  have v := fun x u => aux_sym_10939 a' (s (a := x) u).1.1
  refine ⟨fun i => (e i).1, fun x u => ?_, fun x u => ⟨(v x u).2.2.2, fun y w => (this x u).2 y w (v x u).1⟩⟩
  obtain ⟨y, w, z⟩ := (this x u).1 𝒯 b ⟨T, hT, (v x u).2.2.1⟩ (v x u).2.1
  exact ((this x u).2 y w (v x u).1 z).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩
omit B
include rk
theorem aux_sym_8424 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_2 : aux_sym_6966) (el : nhdsNormExpDef) (aux_sym_4960 : auxDef_11178) (pf : aux_sym_7729) (aux_sym_3724 : auxDef_11151) (sp : auxDef_11956) (aux_sym_4369 : auxDef_8522) (un : auxDef_10752)
    (aux_sym_4565 : auxDef_10205) (aux_sym_3879 : complexEventuallyNhdsDef_30) (mt : mvpolyFinrankComplexDef) : auxDef_6380 := by
  intro D K k r θ B p hp
  have ne := fun q => aux_sym_3679 aux_sym_7353 ch aux_sym_1524 K hp.1 ((el D).1 p hp).1 (q := q)
  obtain ⟨c, hc⟩ := ne p hp.1
  obtain ⟨ρ, C, m, G, φ, G', n, t1, t2, g⟩ := aux_decl_367 (K := K) cn aux_sym_7353 it aux_sym_10261 aux_sym_6691 B aux_sym_4960 pf aux_sym_3724 sp hp.1 hc
  obtain ⟨op, p0, -⟩ := aux_sym_6691 D p hp.1 ρ
  obtain ⟨p0, co⟩ := p0 n
  have pre : ∀ ρ, IsPreconnected (aux_sym_3452 D p ρ) := fun ρ => inter_self (aux_sym_3452 D p ρ) ▸ (aux_sym_10261 D p hp.1).2.2.1 p hp.1 ρ
  have pu := pre ρ
  refine ⟨ρ, ?_⟩
  generalize aux_sym_3452 D p ρ = U at t1 t2 g op p0 co pu ⊢
  have aux_sym_1771 : ∀ f ∈ D.aux_sym_4913, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  obtain ⟨S, hS⟩ : ∃ S : (ℂ ≃+* ℂ) → ℕ → aux_sym_6710 D → aux_sym_6710 D, ∀ σ w f f', (c σ).y' = p → K.J (c σ) w f f' → (∀ x ∈ U, complexEventuallyNhdsDef_25 D f' x) →
      EqOn f' (S σ w f) U := ⟨fun σ w f => Classical.epsilon fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, complexEventuallyNhdsDef_25 D f' x,
    fun σ w f f' e a b => by
      have := Classical.epsilon_spec (p := fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, complexEventuallyNhdsDef_25 D f' x) ⟨f', a, b⟩
      exact (it D _).2.2 _ _ op pu (fun x u => ⟨b x u, this.2 x u⟩) p p0 (e ▸ (aux_sym_1952 aux_sym_7353 a).1 this.1)⟩
  have h_step_5200 : ∀ᶠ σ in aux_sym_10648, EqOn (fun y i => S σ k (θ · i) y) (φ σ) U := (hc.1.and g).mono fun σ a x u => funext fun i =>
    (hS σ k _ _ a.1.2.2.1 (a.2.1 i) (a.2.2.1.aux_sym_5811 aux_sym_7353 i) u).symm
  have al : ∀ᶠ σ in aux_sym_10648, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → aux_sym_6710 D), (∀ i, aux_sym_9784 D (k * j i) (f i)) →
      (∀ i, K.J (c σ) (k * j i) (f i) (S σ (k * j i) (f i))) ∧ ∀ x ∈ U, ∃ d, aux_sym_6738 K k θ (φ σ) σ x d ∧
        ∀ i, K.J d (k * j i) (f i) (S σ (k * j i) (f i)) := (hc.1.and g).mono fun σ ⟨a, b⟩ ι _ j f h => by
    have aux_sym_3129 : (c σ).y' ∈ U := a.2.2.1.symm ▸ p0
    obtain ⟨f', u, v⟩ := aux_sym_4565 D K k r θ B (c σ) (φ σ) U ι j f op co (by rw [a.1]; exact b.2.1) aux_sym_3129 b.1 h
    rw [a.1] at v
    have e := fun i => hS σ _ _ _ a.2.2.1 (u i) fun x m => (v x m).elim fun d z => z.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (z.2 i)
    refine ⟨fun i => aux_sym_10170 aux_sym_7353 (u i) op aux_sym_3129 (e i), fun x m => ?_⟩
    obtain ⟨d, z, z'⟩ := v x m
    exact ⟨d, z, fun i => aux_sym_10170 aux_sym_7353 (z' i) op (z.2.1.symm ▸ m) (e i)⟩
  have cg : ∀ j f, aux_sym_9784 D (k * j) f → ∀ q ∈ U, ∀ x, Tendsto x aux_sym_10648 (𝓝[D.X] q) →
      Tendsto (fun σ => S σ (k * j) f (x σ)) aux_sym_10648 (𝓝 (f q)) := fun j f h q hq x hx => by
    obtain ⟨A, a0, a⟩ := aux_sym_4440 (K := K) aux_sym_7353 rk B h
    obtain ⟨O, o, f', u, v⟩ := (aux_sym_3724 D K _ f p hp.1 ((pf D K _ _ _ B p hp.1 j).1 f h)).2.2 c hc.1 hc.2
    obtain ⟨ρ', -, n', -, s, -⟩ := (aux_sym_10261 D p hp.1).2.2.2 _ (inter_mem o (op p p0).2)
    obtain ⟨op', p1, -⟩ := aux_sym_6691 D p hp.1 ρ'
    have w := al.mono fun σ b => b Unit (fun _ => j) (fun _ => f) fun _ => h
    have z : ∀ᶠ σ in aux_sym_10648, ∀ x ∈ U, complexEventuallyNhdsDef_25 D (S σ (k * j) f) x ∧ ‖S σ (k * j) f x‖ ≤ A * C ^ j := ((w.and a).and g).mono
      fun σ b x m => (b.1.1.2 x m).elim fun d e => ⟨e.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (e.2 ()), (b.1.2 x d _ _ e.1 (e.2 ())).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.2.2.2 x m).1 j) a0)⟩
    exact aux_lem_32113 aux_sym_3879 K op pu (fun x m => (it D f).1.1 h.1.1 x (op x m).1) z p0 (op' p (p1 n').1).2
      ((v.mono fun x m => (s m).1).congr ((((hc.1.and u).and w).and z).mono fun σ b => (it D _).2.2 _ _ op' (pre ρ')
        (fun x m => ⟨b.1.1.2.2 x (s m).1, (b.2 x (s m).2).1⟩) p (p1 n').1
          (b.1.1.1.2.2.1 ▸ (aux_sym_1952 aux_sym_7353 b.1.1.2.1).1 (b.1.2.1 ())))) hq hx
  have : Nonempty (aux_sym_8668 D) := ⟨c (.refl ℂ)⟩
  suffices H : ∀ q ∈ U, ∃ d : (ℂ ≃+* ℂ) → aux_sym_8668 D, (∀ᶠ σ in aux_sym_10648, (d σ).σ = σ ∧ (d σ).y = q ∧ K.lam (d σ) ^ k = K.lam (c σ) ^ k) ∧
      Tendsto (fun σ => (d σ).y') aux_sym_10648 (𝓝 q) ∧ Tendsto (fun σ => (d σ).h) aux_sym_10648 (𝓝 1) ∧
      (∀ w f, k ∣ w → aux_sym_9784 D w f → ∀ᶠ σ in aux_sym_10648, K.J (d σ) w f (S σ w f)) ∧ ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in aux_sym_10648, ∀ x ∈ O, ∀ x' ∈ O,
        aux_sym_5591 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x' by
    choose! d hd using H
    exact ⟨S, d, n, fun q hq => ⟨((hd q hq).1.and (hd p p0).1).mono fun σ a => ⟨a.1.1, a.1.2.1, a.1.2.2.trans a.2.2.2.symm⟩,
      (hd q hq).2⟩, fun ι _ j f h => (al.and h_step_5200).mono fun σ a x m => ((a.1 ι j f h).2 x m).imp fun d z =>
        ⟨aux_sym_6738.aux_decl_314 aux_sym_7353 z.1 op m a.2, z.2⟩⟩
  intro q hq
  have hx := (op q hq).1
  obtain ⟨c', hc'⟩ := ne q hx
  obtain ⟨ρ', _, _, _, ψ, _, n', s1, -, g'⟩ := aux_decl_367 (K := K) cn aux_sym_7353 it aux_sym_10261 aux_sym_6691 B aux_sym_4960 pf aux_sym_3724 sp hx hc'
  obtain ⟨op', q0, -⟩ := aux_sym_6691 D q hx ρ'
  obtain ⟨⟨x, x1, aux_sym_9368⟩, O, o, aux_sym_9412⟩ := aux_decl_68 (K := K) aux_sym_7353 it B aux_sym_4369 mt hx (inter_mem (op q hq).2 (op' q (q0 n').1).2)
    (fun i => ⟨(t1 i).mono inter_subset_left, (s1 i).mono inter_subset_right⟩)
    ((g.and g').mono fun σ a => ⟨fun y u => a.1.2.1 y u.1, fun y u => a.2.2.1 y u.2⟩)
  have aux_sym_8594 := x1.eventually (op q hq).2
  have : aux_sym_10648.NeBot := neBot_of_le (f := pure (RingEquiv.refl ℂ)) (le_inf ((pure_le_principal _).2 fun _ _ => rfl)
    (le_iInf fun z => tendsto_iff_comap.1 (tendsto_pure_nhds (fun σ : ℂ ≃+* ℂ => σ z) _)))
  obtain ⟨d, hd⟩ := (((g.and aux_sym_8594).and ((hc'.1.and g').and aux_sym_9368)).mono fun σ a => (a.1.1.2.2 _ a.1.2).2 q hx (by
    obtain ⟨-, ⟨⟨a1, a2, a3, -⟩, aux_sym_6438, -⟩, s, s0, e⟩ := a
    obtain ⟨s', s1, e'⟩ := MvpolyMatrixNs20.of_complex_lem_712 aux_sym_7353 aux_sym_6438
    rw [a1, a2, a3, e, smul_smul] at e'
    exact ⟨_, mul_ne_zero s1 s0, e'⟩)).choice
  have val : ∀ᶠ σ in aux_sym_10648, ∀ w f f', K.J (d σ) w f f' → σ (f q) = (d σ).s ^ w * f' (x σ) := hd.mono fun σ a w f f' h => by
    have := ((aux_sym_7353 D K _).2.2.2.1 _ _ _ h).2.2.1
    rwa [a.1, a.2.1, a.2.2.1] at this
  have sk : ∀ j, Tendsto (fun σ => (d σ).s ^ (k * j)) aux_sym_10648 (𝓝 1) := fun j => by
    obtain ⟨_, b, -⟩ := B.1
    obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hx)
    have a := aux_sym_7230 (t1 i) (op q hq).2 (aux_sym_1771 _ (b.aux_sym_5811 i) q hx) tendsto_id x1
    have := ((ring_hom_complex_lem_8 (θ q i)).div a n).pow j
    rw [div_self n, one_pow] at this
    refine this.congr' ?_
    filter_upwards [hd, val, a.eventually_ne n] with σ aux_sym_7014 aux_sym_619 aux_sym_2634
    exact (congrArg (· ^ j) ((div_eq_iff aux_sym_2634).2 (aux_sym_619 _ _ _ (aux_sym_7014.2.2.2.1 i)))).trans (pow_mul _ _ _).symm
  refine ⟨d, hd.mono fun σ a => ⟨a.1, a.2.1, a.2.2.2.2.2⟩, (x1.mono_right nhdsWithin_le_nhds).congr'
    (hd.mono fun σ a => a.2.2.1.symm), ?_, ?_, _, inter_mem o (op q hq).2, (aux_sym_9412.and h_step_5200).mono fun σ a y u y' u' e =>
      a.1 y u.1 y' u'.1 (by rw [← a.2 u.2, ← a.2 u'.2]; exact e)⟩
  · have u := mul_nonsing_inv _ (t2 q hq).1.isUnit
    have := ((sk m).smul (hc.2.mul ((t2 q hq).2 x x1))).mul (of_complex_lem_664 (G q)⁻¹)
    rw [one_smul, one_mul, u] at this
    refine this.congr' (hd.mono fun σ a => ?_)
    beta_reduce
    rw [← a.2.2.2.2.1, mul_assoc, ← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one]
  rintro _ f ⟨j, rfl⟩ h
  obtain ⟨e, he, -⟩ := aux_sym_2 D
  obtain ⟨j₁, f₁, 𝒪, _, _, _, r1, aux_sym_9003, -, aux_sym_6212, aux_sym_2337, -⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) q hx
  have one : ∀ w f, ∀ y ∈ D.X, aux_sym_10665.aux_sym_120 D 1 w f y = f y := fun w f y u => by rw [aux_sym_2962.K.aux_eq_lem_1690, L.aux_eq_lem_9070, aux_sym_2962.K.aux_lem_31686 cn u]
  have sep : ∀ᶠ σ in aux_sym_10648, ∀ β ∈ 𝒪, σ (aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ q) = (d σ).s ^ (k * j₁) * S σ (k * j₁) f₁ (x σ) → β = 1 :=
    (eventually_all_finset _).2 fun β b => (eq_or_ne β 1).elim (fun z => .of_forall fun _ _ => z) fun z =>
      (((ring_hom_complex_lem_8 _).sub ((sk j₁).mul (cg j₁ f₁ r1 q hq x x1))).eventually_ne (sub_ne_zero.2 fun w => z (aux_sym_6212 b aux_sym_9003
        (w.trans ((one_mul _).trans (one _ _ q hx).symm))))).mono fun σ w v => (w (sub_eq_zero.2 v)).elim
  filter_upwards [al, aux_sym_8594, hd, val, sep] with σ a1 a2 a3 aux_sym_6438 aux_sym_6135
  obtain ⟨d', u, v⟩ := (a1 Bool (cond · j j₁) (cond · f f₁) fun b => by cases b <;> assumption).2 _ a2
  obtain ⟨-, β, b, -, -, w⟩ := un D K k r θ B e (d σ) d' _ he a3.2.2.2.1 (u.1.trans a3.1.symm) (u.2.1.trans a3.2.2.1.symm) u.2.2
  obtain ⟨β', b', z⟩ := aux_sym_2337 β b
  obtain rfl := aux_sym_6135 β' b' ((congrArg σ (z q hx).1.symm).trans (aux_sym_6438 _ _ _ ((w _ _ _).1 (v false))))
  exact aux_sym_6436 aux_sym_7353 ((w _ _ _).1 (v true)) fun y m => ((z y m).2 ()).trans (one _ _ y m)

end aux_sym_6671.aux_sym_2962.MvpolyPolyNs25
