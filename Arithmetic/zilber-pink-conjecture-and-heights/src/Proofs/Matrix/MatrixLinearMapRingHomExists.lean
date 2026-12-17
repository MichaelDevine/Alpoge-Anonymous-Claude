import Proofs.MvPolynomial.MvpolyMatrixSubmoduleNeZero6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_2962 aux_sym_6671.aux_sym_2962.AuxNs2466 Matrix Complex Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665 (aux_sym_364 aux_sym_4497)
open aux_sym_10665.P (aux_sym_4150)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

section
variable {D : AuxStruct54} {K : AuxStruct76 D} (H : aux_sym_10496) {k w r M : ℕ} {θ θ' θ₂ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ} {J J₂ f f' : aux_sym_6710 D}
  {x y : aux_sym_3583 D.n ℝ} {z z' : ℂ × aux_sym_3583 D.n ℂ} {ξ : aux_sym_3583 D.n ℂ} {d d₂ : aux_sym_8668 D} {g e : aux_sym_5046 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : aux_sym_5527 D.n}
include H
variable (B : AuxStruct50 3 k θ)
include B
theorem aux_sym_10594 (aux_sym_1889 : submoduleDef_111 D e) (S : ringHomComplexDef_48 d.σ θ) (hx : x ∈ D.X) (h : ∀ v, AuxStruct26 K k θ x (D.pm x *ᵥ v) d.σ) (j : K.aux_sym_733 d k θ θ') (l : aux_sym_9593 K k θ θ' ψ J d.y') :
    ∃ a, aux_sym_6738 K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', complexEventuallyNhdsDef_25 D f' (ψ d.y') → K.J d w f (aux_decl_220 w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := complex_eq_lem_438 H d aux_sym_1889 B l ((aux_sym_7531 H three_pos dvd_rfl B d.ok.1).aux_sym_4629 H j) (all H B S aux_sym_1889 hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, aux_sym_6438⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => aux_sym_6438 w f _ f' j (aux_sym_10046 w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans aux_sym_10146, fun i => this _ _ _ (aux_lem_107 H B l.aux_sym_208 i) (((aux_sym_10603 H (j i)).2.2 _).2 (l.aux_sym_5344 i))⟩, this⟩
theorem aux_lem_21270 {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : aux_sym_4497 D (aux_sym_4062 α)) (p : aux_sym_4497 D g) (b : aux_sym_4497 D β) (aux_sym_8407 : β *ᵥ D.y₀ = D.y₀) (s : aux_sym_4062 α * g = g * β)
    (l1 : ∀ u a, complexEventuallyNhdsDef_25 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (aux_sym_1247 : ∀ φ : _ → aux_sym_3583 D.n ℝ, (∀ i, complexEventuallyNhdsDef_25 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : aux_sym_3583 K.N ℂ →L[ℂ] aux_sym_3583 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : aux_sym_8668 D) (l : aux_sym_9593 K k θ θ' ψ J D.y₀) (i : aux_sym_1926 K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, aux_sym_120 D β k (θ' · (I m)) y =
      t * ∏ m, aux_decl_220 k ψ J (aux_sym_120 D (aux_sym_4062 α) k (θ · (I m))) y) (v) : ∃ z, aux_sym_3623 K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := (H.aux_sym_6886 D K 3 k r θ three_pos dvd_rfl B _ l.aux_sym_208).2.1
  obtain ⟨J', l', e'⟩ := l.aux_sym_192 H d p
  have T := aux_sym_8407 ▸ tendsto_nhds_lem_196 b aux_sym_4150
  have j := fun {g} (a : aux_sym_4497 D g) {y} (m : y ∈ D.X) => pow_ne_zero k (aux_sym_2962.K.aux_sym_7843 H.cn a m).1
  have f : aux_sym_4062 α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, aux_sym_8407]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.aux_sym_3679 H, T.eventually (l.aux_sym_3679 H), T (l.aux_decl_25 H aux_sym_9003), l.aux_decl_25 H (tendsto_nhds_lem_196 q l.aux_sym_208 (f.symm ▸ aux_sym_9003 :))] with y aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990
    have u : aux_sym_5591 (θ (ψ (β *ᵥ y))) fun i => aux_sym_120 D β k (θ' · i) y := aux_lem_5831 h_step_28263.aux_sym_187 ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [aux_sym_6212 _ aux_sym_9215 _ h_step_20990 (aux_lem_5831 u (aux_lem_630 (aux_lem_5831 ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.aux_sym_208), funext fun i => by
      simp only [aux_decl_220, aux_sym_120, Pi.smul_apply, smul_eq_mul]; ring⟩ (of_complex_prod_lem (a := fun i => aux_decl_220 k ψ J (aux_sym_120 D (aux_sym_4062 α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ h_step_28263.aux_sym_208)) aux_sym_2778)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (aux_sym_4062 α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := aux_sym_1247 _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have aux_sym_2291 := ((H.it D _).2.1 _ aux_sym_4150 l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := aux_sym_196 (mul_pos B.2.1 a0) aux_sym_2291 (l1 (J' ^ (k * a)) t ((complex_analytic_iff_lem K aux_sym_4150).2
    (((complex_analytic_iff_lem K aux_sym_4150).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.aux_sym_3679 H, T.eventually l'.e, c] with y aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ h_step_28263.aux_sym_208)))
      have g1 := fun y => AuxNs64.aux_sym_7638.det_eq_lem_61 (y := y) H.ch (aux_lem_29022 b.1).2 ((aux_sym_6671.L.eq_of_matrix_lem_759 β _).symm.trans (congrArg aux_sym_135 aux_sym_8407))
      have := aux_sym_2778 fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, aux_decl_220, aux_sym_2962.K.aux_eq_lem_12420 H.cn _ p h_step_28263.aux_sym_208, s, ← aux_sym_2962.K.aux_eq_lem_12420 H.cn _ b h_step_28263.aux_sym_208, aux_sym_120, aux_sym_9215.2, h_step_20990, aux_sym_120,
        (g1 _ h_step_28263.aux_sym_208).trans (g1 _ h_step_28263.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ h_step_28263.aux_sym_208))) (j b h_step_28263.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, aux_sym_9604 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * aux_sym_9604 K k (aux_sym_120 D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.aux_sym_3679 H, c', hL] with y aux_sym_2778 y2 h_step_28263 aux_sym_9215
      have a := complex_analytic_lem_29 K (k := k) y2.aux_sym_208 (aux_lem_33222 (k := k) H d K p y2.aux_sym_208 (aux_lem_107 H B (p.2 _ y2.aux_sym_208) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (aux_sym_120 D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(aux_sym_8597 y2.m 1).eventually aux_sym_2778, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := aux_sym_3487 (K := K) (k := k) (s := u.1) (f := aux_sym_120 D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [AuxStruct76.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [aux_sym_9215] at a
      simp only [aux_sym_9604, aux_sym_3308, eq_of_complex_lem_698, mul_zero, h_step_28263, aux_sym_9215, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [aux_sym_9604, aux_sym_3308, eq_of_complex_lem_698, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin aux_sym_4150)) (aux_decl_274 K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, aux_eq_lem_9731 H p u.2.2.1 (aux_lem_107 H B (p.2 _ u.2.2.1) m), show L w = _ from hw, eq_of_complex_lem_966, mulVec_mulVec _ (g.map ofReal),
    (AuxNs64.aux_sym_7638.aux_eq_lem_7336 (aux_lem_29022 p.1).2 (aux_sym_6671.L.eq_of_matrix_lem_759 g _).symm).1, mulVec_mulVec v, mul_assoc, aux_decl_329 p, mul_one, aux_decl_220]
omit B in
theorem aux_sym_7970 : auxDef_1048 := fun D K k r θ B σ e α N a r' η c hc n aux_sym_1889 aux_sym_3759 aux_sym_5246 B' h_step_13270 sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := aux_sym_2962.K.aux_lem_963 n.1.1
  have f : aux_sym_4062 α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, aux_sym_5923, b, rfl, aux_sym_8407, s, l1, aux_sym_1247⟩ := aux_decl_272 H K hc n
  have h_step_17225 := ((H.cn D).2.1 g aux_sym_5923).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g aux_sym_5923.1.1, one_mulVec]
  let d : aux_sym_8668 D := ⟨σ, _, _, _, 1, hc, aux_sym_4150, aux_lem_29022 h_step_17225.1, one_ne_zero, by
    have : ∀ i j, σ (D.aux_sym_905 (g *ᵥ D.y₀) i j) = D.aux_sym_905 (g *ᵥ D.y₀) i j := fun i j => by simp [AuxStruct54.aux_sym_905, ad, Matrix.sum_apply, aux_sym_135, sc]
    rw [show (D.aux_sym_68 _).map σ = D.aux_sym_68 (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [AuxStruct54.aux_sym_68, sq, mul_apply, this, h_step_13270, map_ofNat],
      ← (AuxNs64.aux_sym_7638.aux_eq_lem_7336 (aux_lem_29022 h_step_17225.1).2 ((aux_sym_6671.L.eq_of_matrix_lem_759 _ _).symm.trans (congrArg aux_sym_135 i))).2, mul_assoc, aux_sym_298.aux_sym_9507.aux_eq_lem_1629 (aux_sym_10665.P.aux_sym_283 hc)]⟩
  have pp := fun x m y m' => of_complex_lem_591 (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : ringHomComplexDef_48 d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := aux_sym_3986 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := aux_sym_3986 (K := K) (d := d) H B rfl aux_sym_3759 aux_sym_5246 B' S hc p
  obtain ⟨t, t0, u⟩ := aux_sym_6453 H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := (H.aux_sym_6886 D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.aux_sym_3679 H, l'.e, eventually_all.2 fun I => ((aux_sym_10603 H (of_complex_lem_368 j I)).2.2 _).1 (u I), l.aux_decl_25 H (e1.symm ▸ aux_sym_9003 :),
      l'.aux_decl_25 H (e2.symm ▸ aux_sym_9003 :)] with y aux_sym_2778 y2 h_step_28263 aux_sym_9215 h_step_20990
    have n := o.model.ne _ aux_sym_2778.aux_sym_208
    have h := (aux_sym_2778.e.self_of_nhdsWithin aux_sym_2778.m).2
    have r := aux_sym_6212 _ h_step_20990 _ aux_sym_9215 (aux_lem_5831 (of_complex_prod_lem a0 (h ▸ smul_ne_zero (pow_ne_zero k aux_sym_2778.n) n) h_step_28263) (aux_lem_630 aux_sym_2778.aux_sym_187))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := h_step_28263 fun _ => i
    simp only [aux_sym_7313, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨aux_sym_2778.aux_sym_208, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := aux_sym_6453 H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362⟩ := complex_eq_lem_410 (K := K) H d q hc
  obtain ⟨n, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := complex_eq_lem_410 (K := K) H d b aux_sym_4150
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, -, aux_sym_3929⟩ := (H.aux_sym_7353 D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, aux_sym_5719, -, -, aux_sym_3314⟩ := (H.aux_sym_7353 D K m).2.2.2.2.2.2.2.1 d (aux_sym_9946.trans f).symm
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, -, -, h_step_39768⟩ := (H.aux_sym_7353 D K v).2.2.2.2.2.2.2.1 x (aux_sym_9368.trans ((aux_sym_1186.trans aux_sym_8407).trans v3.symm))
  have aux_sym_4350 : K.aux_sym_733 d k (complexDef_94 D α k θ) fun y i => (w.s / d.s) ^ k * aux_sym_120 D β k (θ' · i) y := fun i => aux_sym_1626 H (by rw [aux_sym_3055, v1, x1, m1, n1]; rfl)
    (aux_sym_2416.trans (v2.trans aux_sym_1112)) (aux_sym_9490.trans (aux_sym_9616.trans aux_sym_6544)) (by
      rw [aux_sym_4648, aux_sym_647, aux_sym_5719, x1, n1, aux_sym_9071, aux_sym_3185, show ((aux_sym_4062 α).map ofReal).map d.σ = (aux_sym_4062 α).map ofReal from Matrix.ext fun i j => by simp [aux_sym_4062]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (aux_lem_29022 b.1).1)
      change g⁻¹.map ofReal * (aux_sym_4062 α).map ofReal = _ * g⁻¹.map ofReal
      rw [← aux_decl_411, ← aux_decl_411, ← mul_nonsing_inv_cancel_right g (aux_sym_4062 α) aux_sym_5923.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ aux_sym_5923.1.1])
    (h_step_39768 _ _ _ _ (aux_sym_3314 _ _ _ _ (aux_sym_8362 k _ (aux_lem_107 H B (q.2 _ hc) i)) (j i)) ((aux_sym_3929 _ _ _).1 (aux_sym_9878 k _ ((congrArg _ aux_sym_8407).mpr (aux_sym_10603 H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, AuxStruct26 K k θ _ (D.pm _ *ᵥ v) σ := fun v => (aux_lem_21270 H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q aux_sym_5923 b aux_sym_8407 s l1 aux_sym_1247 d l
    ((aux_sym_7531 H three_pos dvd_rfl B hc).aux_sym_4629 H j) e1 ((eventually_all.2 fun I => ((aux_sym_10603 H (of_complex_lem_368 aux_sym_4350 I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [aux_sym_7313, complexDef_94, aux_decl_220, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨aux_sym_2778, y2, h_step_28263⟩, aux_sym_9215⟩ := aux_sym_10594 H B aux_sym_1889 S' hc P j l
  have hη := fun x m i => of_complex_lem_453 (aux_sym_5811 H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.aux_sym_4565 D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) MvpolyMatrixNs20.aux_lem_29820 (H.aux_sym_10261 D _ aux_sym_4150).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := aux_sym_8751 (K := K) H B S' m
    exact aux_sym_2778.trans s.symm ▸ (aux_sym_10594 H B aux_sym_1889 (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 h_step_28263
    fun i => (MvpolyMatrixNs20.aux_sym_332 H.cn H.aux_sym_6198 H.aux_sym_9982 aux_sym_3759 (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : aux_sym_8668 D, c.σ = σ ∧ c.y' = x ∧ K.aux_sym_733 c k θ θ ∧ K.aux_sym_733 c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans aux_sym_2778, z.1.2.1, z.1.2.2, fun i => MvpolyMatrixNs20.aux_lem_11087 H.aux_sym_7353 (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ MvpolyMatrixNs20.aux_lem_29820
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (aux_sym_10603 H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((aux_sym_10603 H (f1 i)).2.2 _).1 (aux_sym_9215 _ _ _ (hη _ l.aux_sym_208 i) (((aux_sym_10603 H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, aux_sym_10146⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (of_ring_hom_complex_lem_53 _ (aux_lem_5831 z (aux_lem_5831 ⟨_, t1, rfl⟩ (MvpolyMatrixNs20.of_complex_lem_712 H.aux_sym_7353 aux_sym_10146))))
  obtain ⟨n, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := MvpolyMatrixNs20.aux_sym_8472 (K := K) H.aux_sym_822 H.aux_sym_7353 c (MvpolyMatrixNs20.aux_sym_10111 aux_sym_5246 m) hy
  obtain ⟨v, v1, v2, -, -, -, -, aux_sym_3314⟩ := (H.aux_sym_7353 D K n).2.2.2.2.2.2.2.1 c (z.trans aux_sym_1186.symm)
  have := fun M k f f' (u : D.AuxStruct153 M k f) (o : δ ∈ D.aux_sym_5807 M) => aux_sym_3314 k f f f' (MvpolyMatrixNs20.aux_lem_11087 H.aux_sym_7353 (aux_sym_9071 k f (aux_sym_5811 H u.1 (z ▸ c.ok.1)))
    (fun _ => MvpolyMatrixNs20.aux_lem_12434 H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans aux_sym_6544, fun i => this _ _ _ _ (B.2.2.1 i) (MvpolyMatrixNs20.aux_sym_10111 aux_sym_5246 m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (aux_sym_10146 i)⟩
end

end aux_sym_4729.aux_sym_6445.AuxStruct4
