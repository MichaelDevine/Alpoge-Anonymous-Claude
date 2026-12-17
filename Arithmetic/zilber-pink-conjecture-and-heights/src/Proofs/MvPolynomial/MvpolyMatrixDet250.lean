import Proofs.MvPolynomial.MvpolyPolySubmoduleLe8
import Proofs.Topology.ComplexTendstoEventually4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.AuxNs317
open Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078 (aux_sym_5591 ex)
variable {κ : Type} {N M k k' : ℕ} {D : AuxStruct54} {f f' : aux_sym_3583 D.n ℝ → ℂ}

def aux_sym_7768 (F : κ → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Prop :=
  ∀ a v, (∀ i, a * F i p + fderiv ℂ (F i) p v = 0) → a = 0 ∧ v = 0

theorem of_complex_deriv_lem_5 [Fintype κ] {Y : Type} {φ : (Fin N → ℂ) → Y} {u : κ → Y → ℂ} {F : κ → (Fin N → ℂ) → ℂ} {p}
    (h : ∀ i, DifferentiableAt ℂ (F i) p) (e : ∀ i, (fun v => u i (φ v)) =ᶠ[𝓝 0] fun v => F i (p + v)) :
    auxDef_8270 φ u ↔ aux_sym_7768 F p := by
  have := aux_decl_204 (fun i => (e i).differentiableAt_iff.2 ((differentiableAt_comp_add_left p).2 ((add_zero p).symm ▸ h i))) 1
    fun _ => 1
  simp only [one_mul, pow_one, Nat.cast_one, (e _).fderiv_eq, fderiv_comp_add_left, add_zero,
    show ∀ i, u i (φ 0) = F i (p + 0) from fun i => (e i).eq_of_nhds] at this
  simp only [auxDef_8270, injective_iff_map_eq_zero, funext_iff (g := (0 : κ → ℂ)), this, Pi.zero_apply]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

abbrev aux_decl_357 (F : Fin (N + 1) → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (F i p) fun q => fderiv ℂ (F i) p (Pi.single q 1)

theorem aux_iff_lem_1460 {F : Fin (N + 1) → (Fin N → ℂ) → ℂ} {p} : (aux_decl_357 F p).det ≠ 0 ↔ aux_sym_7768 F p := by
  have : ∀ w i, (aux_decl_357 F p *ᵥ w) i = w 0 * F i p + fderiv ℂ (F i) p (Fin.tail w) := fun w i => by
    conv_rhs => rw [pi_eq_sum_univ' (Fin.tail w), map_sum]
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, Fin.tail]
  simp only [Ne, ← exists_mulVec_eq_zero_iff, not_exists, not_and, not_imp_not, funext_iff (f := aux_decl_357 F p *ᵥ _), this]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

theorem aux_sym_7768.aux_lem_43 {F : κ → (Fin N → ℂ) → ℂ} {G p} (h : ∀ i, DifferentiableAt ℂ (F i) p) (g : DifferentiableAt ℂ G p)
    (aux_sym_6713 : G p ≠ 0) (n : aux_sym_7768 (fun i v => F i v * G v) p) : aux_sym_7768 F p := fun a v e => by
  obtain ⟨b, rfl⟩ := n (a - fderiv ℂ G p v / G p) v fun i => by
    rw [fderiv_fun_mul (h i) g]
    change _ + (F i p * fderiv ℂ G p v + G p * fderiv ℂ (F i) p v) = 0
    linear_combination G p * e i - F i p * div_mul_cancel₀ (fderiv ℂ G p v) aux_sym_6713
  exact ⟨by simpa using b, rfl⟩

theorem complex_deriv_of_eventually_lem {F : ℕ → (Fin N → ℂ) → ℂ} {G O p} (o : IsOpen O) (m : p ∈ O) (h : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) O)
    (t : TendstoUniformlyOn F G atTop O) (g : DifferentiableAt ℂ G p) (v) :
    Tendsto (fun k => fderiv ℂ (F k) p v) atTop (𝓝 (fderiv ℂ G p v)) := by
  have := ((t.comp fun s : ℂ => p + s • v).tendstoLocallyUniformlyOn.deriv (h.mono fun k a =>
    a.differentiableOn.comp (by fun_prop) fun _ b => b) (o.preimage (by fun_prop))).tendsto_at (a := 0) (by simpa using m)
  rw [← g.lineDeriv_eq_fderiv]
  exact this.congr' (h.mono fun k a => (a p m).differentiableAt.lineDeriv_eq_fderiv)

theorem aux_sym_10662 (γ δ : aux_sym_5527 N) (y) : aux_sym_47 (γ * δ) y = aux_sym_47 γ (aux_sym_47 δ y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Int.castRingHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_sym_324 (y : aux_sym_3583 N ℝ) : aux_sym_47 1 y = y :=
  (congrArg (· *ᵥ y) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (one_mulVec y)
theorem aux_sym_9938 (lv : F.aux_sym_3085) {γ y} (h : γ ∈ D.aux_sym_5807 M) (hy : y ∈ D.X) : aux_sym_47 γ y ∈ D.X :=
  (((lv D M).1 γ).1 h).1.2.subset ⟨y, hy, rfl⟩

theorem aux_lem_7548 (lv : F.aux_sym_3085) (h : D.AuxStruct153 M k f) (e : ∀ y ∈ D.X, f' y = f y) : D.AuxStruct153 M k f' :=
  ⟨⟨h.1.1.imp fun _ a => ⟨a.1, fun y m => (e y m).trans (a.2 y m)⟩, h.1.2.imp fun _ a => a.imp fun _ a y m =>
    e y m ▸ a y m⟩, fun γ a y m => by rw [e y m, e _ (aux_sym_9938 lv a m), h.2 γ a y m]⟩

theorem aux_lem_6664 (s : subalgebraComplexDef_3) (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k' f') : D.AuxStruct153 M (k + k') (f * f') :=
  ⟨(s D).1.elim fun _ a => (a _).1 (mul_mem ((a _).2 h.1) ((a _).2 h'.1)), fun γ a y m => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ a y m, h'.2 γ a y m, pow_add, mul_mul_mul_comm]⟩

theorem aux_sym_7250 (s : subalgebraComplexDef_3) (h : D.AuxStruct153 M k f) (n : ℕ) : D.AuxStruct153 M (n * k) (f ^ n) :=
  ⟨(s D).1.elim fun _ a => (a _).1 (_root_.pow_mem ((a _).2 h.1) n), fun γ a y m => by
    rw [Pi.pow_apply, Pi.pow_apply, h.2 γ a y m, mul_pow, pow_mul']⟩

theorem aux_lem_15541 (M0 : 0 < M) {m : ℕ} {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ closedBall (0 : Fin m → ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := h j
    rw [ex, norm_exp, Real.exp_le_one_iff, show (2 * M : ℂ) = (2 * M : ℝ) by simp]
    simp [-ofReal_mul, div_ofReal_im]
    positivity)

theorem aux_sym_60 (M0 : 0 < M) {m : ℕ} {η : ℝ} (h : 0 < η) :
    closedBall (0 : Fin m → ℂ) 1 ⊆ Metric.ball 0 (Real.exp (Real.pi * η / M)) :=
  closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))

theorem aux_lem_19330 (aux_sym_6249 : aux_sym_4547) (M0 : 0 < M) (h : D.AuxStruct153 M k f) (h' : aux_sym_9538 D k' f') : aux_sym_9538 D (k + k') (f * f') := fun a x m j y t => by
  obtain ⟨η, aux_sym_5940, O, -, o, -, H⟩ := aux_sym_6249 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 m)
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  replace o := o ⟨x, rfl, rfl⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod isCompact_singleton).exists_bound_of_continuousOn
    (a1.continuousOn.mono (Set.prod_mono (aux_sym_60 M0 aux_sym_5940) (Set.singleton_subset_iff.2 o)))
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s s0 => ?_) (by
    simpa using (h' a x m j y t).norm.const_mul C)
  have z : ∀ i, 0 ≤ ((Pi.single j (I * s) : _ → ℂ) i).im := fun i => by
    rw [Pi.single_apply]; split_ifs <;> simp [s0]
  rw [Pi.mul_apply, pow_add, mul_div_mul_comm, ← a2 x m o _ _ (fun i => (neg_lt_zero.2 aux_sym_5940).trans_le (z i)) (t s s0),
    norm_mul, ← norm_pow, ← norm_div, mul_div_assoc, norm_mul, norm_div (_ ^ k)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans
    (hC _ ⟨aux_lem_15541 M0 z, rfl⟩)) (norm_nonneg _)

theorem aux_lem_29828 : aux_sym_4713 (⊤ : aux_sym_5898 N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)

theorem aux_lem_7321 : aux_sym_13 (⊤ : aux_sym_5898 N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [aux_sym_135, aux_sym_8218, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]⟩)

theorem aux_sym_9307 : D.aux_sym_5787 ⊤ D.y₀ := ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828.ge trivial⟩

theorem aux_eq_lem_4174 : D.pm D.y₀ * D.pm D.y₀ = D.pm D.y₀ := by
  have h : D.aux_sym_905 D.y₀ ^ 3 = -D.aux_sym_905 D.y₀ := by
    rw [show D.aux_sym_905 D.y₀ = ofRealHom.mapMatrix (ad D.L ℝ D.y₀) from Matrix.ext fun _ _ => by
      simp [AuxStruct54.aux_sym_905, ad, aux_sym_135, Matrix.sum_apply], ← map_pow, D.mem.1, map_neg]
  rw [AuxStruct54.pm, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, I_mul_I, smul_mul_assoc, mul_smul_comm,
    (pow_succ _ 2).symm.trans h, (pow_succ' _ 2).symm.trans h, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ _ 3, h,
    neg_mul, ← sq (D.aux_sym_905 D.y₀)]
  module

theorem aux_eq_lem_6733 (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) (c : aux_sym_298.AuxStruct68 D) : D.aux_sym_5355 ⊤ D.y₀ = c.N := by
  obtain ⟨a, -, -, b⟩ := ((ch D).1 _ aux_sym_9307.1).2 _ aux_sym_9307.1
  rw [← (aux_sym_10256 D _ _ aux_sym_9307).2.2.2.2.2.2.1, ← Module.finrank_fin_fun ℂ (n := c.N),
    ← LinearMap.finrank_range_of_inj (f := c.B.mulVecLin) c.op.2.2.2.1]
  refine congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) (le_antisymm (fun ξ h => ?_) ?_)
  · replace h : D.pm D.y₀ *ᵥ ξ = ξ := h.2.elim fun _ e => e ▸ (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) aux_eq_lem_4174)
    obtain ⟨t, ⟨y, m, e⟩, t0⟩ := (((tendsto_nhdsWithin_iff (f := fun t : ℂ => D.co D.y₀ D.y₀ + t • ξ)).2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), .of_forall fun t => by
        rw [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, a, h]⟩).eventually (b _ self_mem_nhdsWithin) |>.and
          self_mem_nhdsWithin).exists
    exact (Submodule.smul_mem_iff _ t0).1 (((LinearMap.range c.B.mulVecLin).add_mem_iff_right
      ⟨_, (c.bij.2 _ aux_sym_9307.1).2.2⟩).1 ⟨_, (c.bij.2 y m).2.2.trans e⟩)
  · rintro _ ⟨v, rfl⟩
    have h : D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := by rw [mulVec_mulVec, c.op.2.2.2.2]
    exact ⟨aux_lem_7321.ge trivial, _, h⟩

theorem aux_sym_5969 (aux_sym_1403 : aux_sym_298.auxDef_229) (s : subalgebraComplexDef_3) (aux_sym_6886 : complexTendstoEventuallyDef_2) (c : aux_sym_298.AuxStruct68 D) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) {x} (m : x ∈ D.X) :
    ∀ᶠ k in atTop, ∃ E : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ, (∀ i, D.AuxStruct153 M k (E i) ∧ aux_sym_5701 D k (E i)) ∧
      aux_sym_7768 (fun i v => E i (c.pt v)) (c.cd x) := by
  obtain ⟨𝓗, h1, -, h2, h3⟩ := aux_sym_1403 D c
  obtain ⟨g, O, o, -, H⟩ := aux_sym_6886 D M M0 aux_sym_7414 x m
  obtain ⟨x1, aux_sym_9368, -⟩ := c.bij.2 x m
  let G : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ := Fin.cons 1 fun p v => v p
  choose E e1 e2 _ using fun i => H _ ((h1 (G i)).1 (i.cases (one_mem _) h2))
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := _root_.mem_nhds_iff.1 (inter_mem (c.op.1.mem_nhds x1) (tendsto_nhdsWithin_iff.2
    ⟨(c.aux_sym_5420.1 _ x1).continuousAt, mem_of_superset (c.op.1.mem_nhds x1) fun v a => (c.bij.1 v a).1⟩ (aux_sym_9368.symm ▸ o)))
  have j := (h3 _).1 ((s D).2.1 g).1
  have t : ∀ i, TendstoUniformlyOn (fun k v => E i k (c.pt v) * D.aux_sym_9256 g (c.pt v) ^ k) (G i) atTop U := fun i =>
    (((e2 i).comp c.pt).mono fun v a => (u1 a).2).congr_right fun v a => congrArg (G i) (c.bij.1 v (u1 a).1).2
  have : Tendsto (fun k => aux_decl_357 (fun i v => E i k (c.pt v) * D.aux_sym_9256 g (c.pt v) ^ k) (c.cd x)) atTop (𝓝 (aux_decl_357 G (c.cd x))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (Fin.cases ((t i).tendsto_at aux_sym_10939) fun q => complex_deriv_of_eventually_lem aux_sym_8753 aux_sym_10939 ((e1 i).mono
      fun k a => (((h3 _).1 a.1.1.1).mul (j.pow k)).mono fun v a => (u1 a).1) (t i)
        (i.cases (differentiableAt_const _) fun p => differentiableAt_apply p _) _)
  filter_upwards [eventually_all.2 e1, ((continuous_id.matrix_det.tendsto _).comp this).eventually_ne (aux_iff_lem_1460.2
    fun a v e => by
      obtain rfl : a = 0 := by simpa [G] using e 0
      exact ⟨rfl, funext fun p => by simpa [G, (hasFDerivAt_apply p _).fderiv] using e p.succ⟩),
    ((t 0).tendsto_at aux_sym_10939).eventually_ne one_ne_zero] with k a b n
  exact ⟨fun i => E i k, a, .aux_lem_43 (fun i => ((h3 _).1 (a i).1.1.1 _ x1).differentiableAt)
    ((j _ x1).pow k).differentiableAt (right_ne_zero_of_mul n) (aux_iff_lem_1460.1 b)⟩

theorem aux_sym_199 {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) (aux_sym_5270 : 0 < k) : ∀ᶠ j in atTop, P (k * j) :=
  (tendsto_id.const_mul_atTop' aux_sym_5270).eventually h

theorem aux_sym_1979 (ch : aux_sym_6671.N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1403 : aux_sym_298.auxDef_229) (wo : aux_sym_298.complexDef_385) (s : subalgebraComplexDef_3) (aux_sym_6886 : complexTendstoEventuallyDef_2) (aux_sym_6249 : aux_sym_4547) (aux_sym_2926 : auxDef_9742) (a0 : auxDef_4933)
    (c : aux_sym_298.AuxStruct68 D) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) : ∃ (k : ℕ) (A : AuxNs573 D.X c.N), 0 < k ∧
      (∀ x : D.X, ∀ᶠ v in 𝓝 0, (A.φ x v).1 = c.pt (c.cd x + v)) ∧
      ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.AuxStruct153 M (k * j) f ∧ φ = fun x => f x.1) ∧ (φ ∈ A.J j → ∃ f,
        (∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_9538 D (k * j) (aux_sym_120 D γ (k * j) f)) ∧ φ = fun x => f x.1) := by
  classical
  have := a0 D M ⊤ _ M0 aux_sym_7414 aux_sym_9307
  have ir := (aux_sym_10256 D _ _ aux_sym_9307).2.2.2.2.2.2.2.1
  rw [show D.aux_sym_179 ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (aux_lem_29828.ge trivial)] at this ir
  rw [aux_eq_lem_6733 ch aux_sym_10256 c] at this
  obtain ⟨k, A, aux_sym_5270, H⟩ := this
  obtain ⟨φ, ev⟩ : ∃ φ : D.X → (Fin c.N → ℂ) → D.X, ∀ x, ∀ᶠ v in 𝓝 0, (φ x v).1 = c.pt (c.cd x + v) :=
    ⟨fun x v => if h : c.cd x + v ∈ c.Ω then ⟨_, (c.bij.1 _ h).1⟩ else x, fun x => (((continuous_const_add _).tendsto' 0 _
      (add_zero _)).eventually (c.op.1.mem_nhds (c.bij.2 x x.2).1)).mono fun v h => congrArg Subtype.val (dif_pos h)⟩
  have aux_sym_5420 : ∀ {w f} (x : D.X), D.AuxStruct153 M w f → AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd x) := fun x h =>
    ((aux_sym_1403 D c).choose_spec.2.2.2 _).1 h.1.1 _ (c.bij.2 x x.2).1
  have im : ∀ {w} {f : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ} (x : D.X), (∀ i, D.AuxStruct153 M w (f i)) →
      (auxDef_8270 (φ x) (fun i y => f i y.1) ↔ aux_sym_7768 (fun i v => f i (c.pt v)) (c.cd x)) := fun x h =>
    of_complex_deriv_lem_5 (fun i => (aux_sym_5420 x (h i)).differentiableAt) fun i => (ev x).mono fun _ => congrArg _
  refine ⟨k, ⟨A, φ, ⟨⟨_, aux_sym_9307.1⟩⟩, fun i j => ⟨fun u h => (H j u).1.2 (((H j u).2.1 h).imp fun _ a => ⟨a.1, a.2.2⟩),
    fun u h => ?_⟩, fun x => ⟨Subtype.ext ((ev x).self_of_nhds.trans (by rw [add_zero, (c.bij.2 x x.2).2.1])),
      fun j u h => ?_⟩, fun x => ?_, fun j u h => ?_⟩, aux_sym_5270, ev, fun j u => ⟨(H j u).1, fun h =>
        ((H j u).2.1 h).imp fun _ a => a.2⟩⟩
  · obtain ⟨f, a, rfl⟩ := (H i u).1.1 h
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · obtain ⟨g, b, rfl⟩ := (H j u).1.1 h
      exact ⟨(H _ _).1.2 ⟨_, mul_add k i j ▸ aux_lem_6664 s a b, rfl⟩, fun e => (ir f g a.1.1 b.1.1 fun y m =>
        congrFun e ⟨y, m⟩).imp (fun z => funext fun x => z x.1 x.2) fun z => funext fun x => z x.1 x.2⟩
    · obtain ⟨g, b, d, rfl⟩ := (H j u).2.1 h
      refine (H _ _).2.2 ⟨_, mul_add k i j ▸ aux_lem_6664 s a b, fun γ t => ?_, rfl⟩
      rw [mul_add, show aux_sym_120 D γ (k * i + k * j) (f * g) = aux_sym_120 D γ (k * i) f * aux_sym_120 D γ (k * j) g from funext fun y => by
        rw [Pi.mul_apply, aux_sym_120, aux_sym_120, aux_sym_120, pow_add, Pi.mul_apply, mul_div_mul_comm]]
      exact aux_lem_19330 aux_sym_6249 M0 (((s D).2.2 γ _ f t).2.1 M a) (d γ t)
  · obtain ⟨f, a, rfl⟩ := (H j u).1.1 h
    exact ((aux_sym_5420 x a).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).congr
      ((ev x).mono fun _ e => congrArg f e.symm)
  · obtain ⟨j, ⟨E, a, n⟩, aux_sym_3336⟩ := ((aux_sym_199 (aux_sym_5969 aux_sym_1403 s aux_sym_6886 c M0 aux_sym_7414 x.2) aux_sym_5270).and (eventually_gt_atTop 0)).exists
    obtain ⟨i, b⟩ : ∃ i, E i x ≠ 0 := by
      by_contra! z
      exact one_ne_zero (n 1 0 fun i => by simp [(c.bij.2 x x.2).2.1, z]).1
    exact ⟨⟨j, _, (H j _).2.2 ⟨E i, (a i).1, fun γ t => aux_sym_2926 D _ _ (mul_pos aux_sym_5270 aux_sym_3336) (((s D).2.2 γ _ _ t).2.2 (a i).2), rfl⟩,
      b⟩, j, _, aux_sym_3336, fun i => (H j _).1.2 ⟨E i, (a i).1, rfl⟩, (im x fun i => (a i).1).2 n⟩
  · choose f a b using fun i => (H j _).1.1 (h i)
    obtain rfl := funext b
    refine ⟨_, _, (H _ _).1.2 ⟨_, aux_sym_7250 s (wo D c M _ f a) k, rfl⟩, fun x => ?_⟩
    rw [im x a, ← aux_iff_lem_1460, Pi.pow_apply, pow_ne_zero_iff aux_sym_5270.ne']
    simp only [aux_decl_357, (c.bij.2 x x.2).2.1]

def mvpolyLinIndepComplexDef_2 : Prop := ∀ (D : AuxStruct54) (M m : ℕ), 0 < M → 3 ∣ M → 0 < m → ∃ (r : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ), ∃ 𝒯,
  ((∀ T ∈ 𝒯, T.card = 1) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∃ w, m ∣ w ∧ 0 < w ∧ ∀ j f, D.AuxStruct153 M (w * j) f ↔
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) ∧ D.Base M θ 𝒯

theorem aux_lem_29121 (ch : aux_sym_6671.N.aux_sym_8136) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229) (wo : aux_sym_298.complexDef_385) (s : subalgebraComplexDef_3) (aux_sym_6886 : complexTendstoEventuallyDef_2)
    (aux_sym_6249 : aux_sym_4547) (aux_sym_2926 : auxDef_9742) (a0 : auxDef_4933) (aux_sym_3836 : auxDef_7998) (fg : mvpolyLinIndepComplexDef) : mvpolyLinIndepComplexDef_2 := fun D M μ M0 aux_sym_7414 aux_sym_3731 => by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨k, A, aux_sym_5270, ev, H⟩ := aux_sym_1979 ch aux_sym_10256 aux_sym_1403 wo s aux_sym_6886 aux_sym_6249 aux_sym_2926 a0 c M0 aux_sym_7414
  obtain ⟨e, r, θ, 𝒯, aux_sym_6713, e0, g1, g2, aux_sym_8244, aux_sym_10718⟩ := fg _ _ A μ aux_sym_3731
  choose u u1 aux_sym_8753 using fun i => (H _ _).1.1 ((g1 1 fun x => θ x i).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun x =>
    (MvPolynomial.eval_X i).symm⟩)
  obtain rfl : θ = fun x i => u i x.1 := funext₂ fun x i => congrFun (aux_sym_8753 i) x
  rw [mul_one] at u1
  have aux_sym_6643 := mul_pos aux_sym_5270 e0
  have aux_sym_4002 : ∀ j f, D.AuxStruct153 M (k * e * j) f ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧
      ∀ y ∈ D.X, f y = eval (fun i => u i y) P := fun j f => by
    rw [mul_assoc]
    exact ⟨fun h => ((g1 j _).1 ((H _ _).1.2 ⟨f, h, rfl⟩)).imp fun _ a => ⟨a.1, fun y m => a.2 ⟨y, m⟩⟩, fun ⟨P, a, b⟩ =>
      ((H _ _).1.1 ((g1 j fun x => f x.1).2 ⟨P, a, fun x => b x.1 x.2⟩)).elim fun _ h => aux_lem_7548 lv h.1 fun y m =>
        congrFun h.2 ⟨y, m⟩⟩
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => g2.ne ⟨y, m⟩ trivial (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (aeval_eq_of_mvpoly_lem_2 v t h)
  have aux_sym_4502 : ∀ a : D.AuxNs3719, ∃ Θ, a.Ext M (fun y i => u i y) 𝒯 Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.aux_sym_1065 (a.aux_sym_4347 z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x ^ (k * e) = u i y :=
    fun a => by
      obtain ⟨η, aux_sym_5940, O, aux_sym_9003, aux_sym_6212, aux_sym_2337, T⟩ := aux_sym_6249 D M a _ M0 a.aux_sym_1588.1 a.aux_sym_1588.2
      choose Θ t1 t2 aux_sym_9222 using fun i => T _ _ (u1 i)
      have aux_sym_6682 := Set.prod_mono (aux_sym_60 (m := a.m) M0 aux_sym_5940) aux_sym_6212
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (aux_sym_6682 m), fun p m T t z => ?_, η, aux_sym_5940,
        fun x m => ((((ch D).1 _ aux_sym_9307.1).1 x (a.aux_sym_1588.2 m)).eventually (aux_sym_9003.mem_nhds (aux_sym_6212 ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 aux_sym_5940).trans_le (p j)
        (aux_sym_2337 x (a.aux_sym_1588.2 m) (aux_sym_6212 ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.aux_sym_1588.2 m) (aux_sym_6212 ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, rfl, b⟩ := aux_sym_8244 T t
      obtain ⟨f, f1, f2⟩ := (H _ _).2 b
      refine (Finset.prod_singleton _ _).trans (aux_sym_9222 i (fun a x m j y t => (f1 1 (((lv D M).1 1).1 (one_mem _)).1 a x m j y
        t).congr' ((eventually_ge_atTop 0).mono fun l aux_sym_7933 => congrArg (· / _) ?_)) p (aux_sym_6682 m) z)
      obtain ⟨i', n⟩ := Function.ne_iff.1 (g2.ne ⟨_, (t l aux_sym_7933).1⟩ trivial)
      have := (u1 i').2 1 (one_mem _) _ (t l aux_sym_7933).1
      rw [aux_sym_324, eq_comm, mul_eq_right₀ n] at this
      rw [aux_sym_120, aux_sym_324, show D.aux_sym_9256 (aux_sym_364 D 1) _ ^ _ = 1 from this, div_one]
      exact (congrFun f2 ⟨_, (t l aux_sym_7933).1⟩).symm
  refine ⟨r, fun y i => u i y, 𝒯, ⟨fun T t => (aux_sym_8244 T t).elim fun _ a => a.1 ▸ rfl, aux_sym_6713.2, _, aux_sym_6713.1.mul_left k, aux_sym_6643, aux_sym_4002⟩,
    fun i => (u1 i).1, ⟨_, aux_sym_6643, aux_sym_4002⟩, ⟨fun y m => g2.ne ⟨y, m⟩ trivial, fun y m =>
    g2.aux_sym_4076 ⟨y, m⟩ trivial, fun z a b h => (g2.image z a b fun j P p q => h j P p fun y m => q ⟨y, m⟩ trivial).elim
      fun x a => ⟨x.1, x.2, a.2⟩⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (aux_sym_4502 a).imp fun _ h => h.1, (aux_sym_3836 D M M0 aux_sym_7414).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (aux_sym_4502 a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ y' ≠ y) → ∃ E : ℕ → aux_sym_3583 D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.AuxStruct153 M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * aux_decl_156 D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (aux_decl_156 D y' * aux_decl_156 D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := aux_sym_6886 D M M0 aux_sym_7414 y m
      obtain ⟨E, e1, e2, aux_sym_7858⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, aux_sym_7858 y' m' n⟩
    obtain ⟨E, e1, e2, aux_sym_7858⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← aux_sym_10662, inv_mul_cancel, aux_sym_324]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (aux_sym_199 ((e1.and d1).and ((aux_sym_7858.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) aux_sym_6643).exists
    obtain ⟨P, a1, a2⟩ := (aux_sym_4002 j _).1 a
    obtain ⟨Q, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_4002 j _).1 b
    rw [a2 y m, a2 y' m', aux_sym_6691 y m, aux_sym_6691 y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ aux_sym_8407, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have aux_sym_5420 := fun i => (((aux_sym_1403 D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    obtain rfl := ((of_complex_deriv_lem_5 aux_sym_5420 fun i => (ev ⟨_, m⟩).mono fun _ => congrArg (u i)).1 (aux_sym_10718 ⟨_, m⟩) (-t) v fun i => by
      have := HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 (aux_sym_5420 i).hasFDerivAt d
      rw [← (this.congr_of_eventuallyEq (f₁ := fun t => u i (y t)) (n.mono fun t m =>
        congrArg (u i) (c.bij.2 _ m).2.1.symm)).deriv, h i, neg_mul]
      exact neg_add_eq_zero.2 (congrArg (t * u i ·) (c.bij.2 _ m).2.1)).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨aux_sym_1323, x, x1, rfl⟩ z
    obtain ⟨j, f, aux_sym_3336, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (aux_sym_4002 j _).1 (aux_sym_7250 s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ (k * e)) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 aux_sym_1323)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨aux_sym_1323, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, aux_sym_2778, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y aux_sym_2778.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z aux_sym_2778) (k * e)
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y aux_sym_2778.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ (k * e)] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow aux_sym_3336.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

theorem aux_sym_363 (h : mvpolyLinIndepComplexDef_2) : auxDef_369 := fun D M M0 aux_sym_7414 => Exists₃.imp (fun _ _ _ => And.right) (h D M 1 M0 aux_sym_7414 one_pos)

end aux_sym_6671.aux_sym_10665.AuxNs317
