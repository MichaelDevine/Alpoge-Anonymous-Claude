import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly138

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38 AuxNs38)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n N : ℕ} {c : AuxNs165 μ n} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M} {x : T.X}

theorem aux_mem_lem_2199 (o : AuxNs895 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem aux_lem_25286 (a : AuxStruct8 m n) (h : T.ev x a.u ≠ 0) : a.AuxStruct101 x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem aux_mem_lem_910 (a : AuxStruct8 m n) : a.u ∈ T.aux_sym_35 m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := aux_sym_4014) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin aux_sym_4014 (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem aux_lem_13484 (aux_sym_3262 : aux_decl_878 μ o m ψ) {a : AuxStruct8 m n} {ε} (h : a.aux_sym_6738 x ε) (f : a.A) : aux_sym_9184 μ (o.pr x) (ψ f) (ε f) :=
  (aux_sym_3262.val _ _ _).1 (aux_lem_360 (h.2 f))
theorem continuous_lem_157 (K : AuxStruct76 D) (o : AuxNs895 T D) {j : ℕ} {u : T.R} (h : T.aux_sym_235 j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.aux_sym_10587 u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact aux_sym_10665.P.continuous_lem_21 K.toAuxStruct68 ((o.aux_sym_4243 M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem complex_deriv_eq_of_dist_lem_2 (K : AuxStruct76 D) {w : ℂ → aux_sym_3583 D.n ℝ} (h : D.AuxNs4853 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.aux_sym_1303.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem deriv_sum_of_complex_lem_8 {w : ℂ → aux_sym_3583 D.n ℝ} (h : D.AuxNs4853 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.aux_sym_8954 (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := complex_deriv_eq_of_dist_lem_2 K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((aux_sym_2962.Ab.aux_sym_9192 K.toAuxStruct68 r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (aux_sym_9184.aux_sym_39 r.1 (fun j => aux_sym_9184.mul r.1 ⟨mem_of_complex_lem_68 r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure AuxStruct249 (a : AuxStruct8 m n) (P : aux_sym_6279 a.A N n) (c : AuxNs165 μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.AuxNs149
  aux_sym_10975 : a.AuxNs346 P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  aux_sym_5923 : ∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem aux_sym_6142 (aux_sym_4826 : AuxNs2474) (va : auxDef_663) (pt : auxDef_2992) (hk : algHomSubringComplexDef) (aux_sym_3262 : aux_decl_878 μ o m ψ) {a a' : AuxStruct8 m n} {P P' c' 𝓔 h_step_38375} (h : AuxStruct249 (N := N) o ψ a P c 𝓔)
    (h' : AuxStruct249 (N := N) o ψ a' P' c' h_step_38375) (g : T.G) (π) (p : aux_sym_5800 g π) : ∃ e, P.aux_sym_328 a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : aux_sym_5046 N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        h_step_38375.map (μ.val (o.pr (g • x))) * aux_decl_38 (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := aux_sym_3262.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.toAuxStruct245 a'.toAuxStruct245 c c' _ _ P P' 𝓔 h_step_38375 g π π' aux_sym_3262 h.ok h'.ok h.aux_sym_10975 h'.aux_sym_10975
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.aux_sym_5923 x (aux_lem_25286 a u)
  have r' := h'.aux_sym_5923 _ (aux_lem_25286 a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => aux_lem_13484 aux_sym_3262
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => aux_lem_13484 aux_sym_3262
  rw [o.eqv] at r' t' ⊢
  have aux_sym_5985 := fun y {B : Subring T.F} {P : aux_sym_6279 B N n} {c : AuxNs165 μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.aux_sym_8954 y)
    (v : ∀ f : B, aux_sym_9184 μ y (ψ f) (ε f)) =>
    aux_mem_lem_2680 (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (aux_sym_7001 r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => aux_surjective_lem_18 va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (det_lem_41 g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (eq_of_derivation_complex_lem_20 _ _).symm
  have s := (aux_sym_4826 N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← aux_eq_lem_7682 c (pull c' (det_lem_41 g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((of_det_lem_24 c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (aux_sym_3262.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (AuxNs3395.mul r.1 (S := h_step_38375.map π') (fun i k => have q := (pl _).1.2 (aux_sym_5985 _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (AuxNs3395.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨aux_sym_5985 _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem aux_sym_5093 {s : AuxNs38} (aux_sym_5284 : (aux_sym_9261 s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : aux_sym_6279 A s.N n} {ε : A →+* ℂ} {g : aux_sym_5046 s.N ℂ}
    (gi : aux_sym_5294 P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : aux_sym_3583 s.N ℂ} {e : aux_sym_5046 s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, aux_sym_7933, l1⟩ := aux_lem_29281
  let e₁ : aux_sym_5046 s.N aux_sym_4014 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = aux_sym_4014.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply aux_sym_4014.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [aux_sym_6279.ad, aux_decl_296, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((aux_sym_7933 _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← aux_eq_zero_lem_1359 (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (aux_sym_9261 s.L S).det = ((aux_sym_9261 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 s.L ℤ)).symm
  exact (aux_sym_7933 _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (aux_lem_2096 (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ aux_sym_5284)))) this)) i)

theorem aux_lem_5058 : auxDef_11559 := fun c2 el aux_sym_4826 aux_sym_4711 fs va aux_sym_1009 pt aux_sym_5495 ln aux_sym_10007 sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := aux_sym_5495 D K
  obtain ⟨ψ, aux_sym_3262⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, aux_sym_3597⟩ := sp D
  suffices ∀ x, ∃ a : AuxStruct28 o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, AuxStruct249 o ψ a.toAuxStruct8 a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨aux_mem_lem_910 _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, aux_sym_3262.cm, fun i j g π p => by
      simpa only [a3] using aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, aux_sym_3354⟩ := ((va T).2.2 m s.m).1 (aux_sym_3597.1.trans o.can.2.symm) x
  obtain ⟨c, hc, aux_sym_5923⟩ := aux_sym_3262.co _ a₀
  obtain ⟨L, h_step_3384, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, h_step_31410, hs, h_step_41364⟩ := aux_sym_10007 T D o m K μ ψ _ a₀ c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL s E₀ aux_sym_3597
  obtain ⟨τ, h_step_29505⟩ := ta D s l H ν 𝒬 E₀ sh aux_sym_3597 T o m K μ ψ a₀ c x L P₀ 𝓔 aux_sym_3262 aux_sym_5923 aux_sym_3354 hL h_step_31410 h_step_41364
  obtain ⟨S, hS⟩ := aux_sym_4711 _ _ L { P₀ with τ := τ } 𝒬 ⟨h_step_31410.1, h_step_31410.2, h_step_31410.3, h_step_31410.4, h_step_31410.5, h_step_31410.6, h_step_31410.7⟩
  obtain ⟨a, rfl, aux_sym_8594, aux_sym_6180⟩ := aux_sym_1009 T m _ a₀ x (S.image Subtype.val) aux_sym_3354 fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨aux_sym_8806, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x aux_sym_8594).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, aux_sym_6180 _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : AuxStruct249 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, aux_sym_5923,
    (aux_lem_21738 (φ := ψ.comp L.subtype) up ⟨h_step_41364.1, h_step_41364.2⟩ :)⟩
  have aux_sym_8983 : AuxNs2181 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_step_29505 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← eq_of_ring_hom_lem_52 (ψ.comp L.subtype), MvPolynomial.map_map, eq_of_ring_hom_lem_52]; rfl
  have f := fun x ε (h : a.aux_sym_6738 x ε) => fr D s l H ν 𝒬 E₀ sh aux_sym_3597 K μ c a.A P _ 𝓔 _ ε ok dt.re (aux_sym_5923 x (aux_lem_25286 a h.1)) (aux_lem_13484 aux_sym_3262 h)
  have iso : ∀ x ε, a.aux_sym_6738 x ε → ∃ g, AuxNs199 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 aux_sym_8983).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.aux_sym_10975, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q aux_sym_8983).1, fun γ p => ?_, fun aux_sym_4870 z hd => ?_⟩, fun x w u aux_sym_7481 aux_sym_6643 => ?_⟩,
    aux_sym_8594, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => aux_sym_8594 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ aux_lem_29650 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← mvpoly_eq_of_matrix_ring_hom_lem_2, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (aux_mem_lem_910 a γ p ▸ (T.aux_sym_2867 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => aux_sym_10978 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.aux_sym_10975 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (aux_sym_4826 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : aux_sym_5046 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, aux_sym_6279.aux_sym_281]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((aux_sym_3262.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (AuxNs3395.aux_sym_62 (aux_mem_lem_2199 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (aux_mem_lem_2199 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (aux_lem_12350 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := matrix_eq_lem_2 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have aux_sym_9569 : ∀ Q : Polynomial ℚ, V * aux_decl_38 (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show aux_decl_38 _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine aux_sym_5093 (sh.aux_sym_8325.1 ▸ sh.aux_sym_8325.2.1.aux_sym_9261) gi (fun f => aux_sym_4870 _ _ (aux_lem_360 (h.2 f))) (fun i j => aux_sym_4870 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (aux_decl_336 (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_sym_9569, ← a3]
    exact congrArg (fun M : aux_sym_5046 D.n ℂ => g * (V * M)) (aux_eq_lem_10227 (Rat.castHom ℂ) z).symm
  · have aux_sym_8248 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := complex_deriv_eq_of_dist_lem_2 K aux_sym_7481 (Metric.mem_ball_self one_pos)
      aux_sym_6643 ▸ ((aux_sym_2962.Ab.tendsto_nhds_lem_177 K.toAuxStruct68 (aux_sym_7481.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((continuous_lem_157 K o a.hu.1 _
      (aux_mem_lem_2199 o x)).tendsto.comp aux_sym_8248).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (aux_sym_7481.2.1 z p1)).1
    have r := e ▸ aux_sym_5923 _ (aux_lem_25286 a p2)
    have v := e ▸ aux_lem_13484 aux_sym_3262 h
    have h_step_43641 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (aux_lem_13484 aux_sym_3262 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (aux_sym_7481.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((deriv_sum_of_complex_lem_8 aux_sym_7481 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (deriv_sum_of_complex_lem_8 aux_sym_7481 p1 r (h_step_43641 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (AuxNs3395.mul r.1 (fun _ _ => v _) (fun i k => ⟨h_step_43641 i k, rfl⟩) i k).2)

end aux_sym_6671.aux_sym_7961.P
