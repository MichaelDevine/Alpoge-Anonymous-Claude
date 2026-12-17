import Proofs.MvPolynomial.MvpolyPolyMatrix214
import Proofs.Matrix.MatrixLinearMapRingHomEq13
import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.Polynomial.PolyMatrixDetEq65

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxStruct292
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_2962.Ab
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (aux_sym_9938)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)

structure aux_sym_10496 : Prop where
  cn : aux_sym_10665.auxDef_10560
  aux_sym_822 : aux_sym_7375
  aux_sym_7353 : mvpolyTraceRingHomDef
  aux_sym_2 : complexEventuallyNhdsDef_17
  it : auxDef_4442
  rk : mvpolyPolyComplexDef_8
  un : auxDef_10752
  aux_sym_4565 : auxDef_10205
  aux_sym_3452 : matrixNhdsIUnionDef
  el : nhdsNormExpDef
variable {D : AuxStruct54} (K : AuxStruct76 D) (H : aux_sym_10496) {k w r : ℕ} {f f' g g' : aux_sym_6710 D} {x y y' : aux_sym_3583 D.n ℝ} {c d : aux_sym_8668 D} {a : aux_sym_5046 D.n ℚ}
  {β γ : aux_sym_5527 D.n} {e : aux_sym_5046 D.n ℝ} {θ η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {h h' : aux_sym_5046 D.n ℂ}

theorem aux_decl_78 (σ : ℂ ≃+* ℂ) (A B : aux_sym_5046 D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem eq_of_ring_hom_complex_lem_24 (σ : ℂ ≃+* ℂ) : (aux_decl_38 D a).map σ = aux_decl_38 D a := Matrix.ext fun i j => by simp [aux_decl_38, aux_sym_4062]
theorem aux_eq_lem_12289 (a b : aux_sym_5046 D.n ℚ) : aux_decl_38 D (a * b) = aux_decl_38 D a * aux_decl_38 D b :=
  (congrArg (·.map ofReal) (L.aux_eq_lem_15563 a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem aux_eq_lem_4573 (γ : aux_sym_5527 D.n) : aux_sym_4062 (aux_sym_5088 γ) = L.aux_sym_7426 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_8680 (γ : aux_sym_5527 D.n) : aux_decl_38 D (aux_sym_5088 γ) = aux_sym_364 D γ := Matrix.ext fun i j => by simp [aux_decl_38, aux_sym_4062, aux_sym_5088, aux_sym_364]
theorem aux_eq_lem_9126 : aux_sym_120 D (aux_sym_4062 (aux_sym_5088 γ)) k f = aux_sym_10665.aux_sym_120 D γ k f := by rw [aux_eq_lem_4573, aux_sym_2962.K.aux_eq_lem_1690]
theorem aux_lem_29820 : AuxNs231 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem aux_eq_lem_7091 (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k f x = aux_sym_10665.aux_sym_120 D γ k g x :=
  congrArg (· / _) (e _ (aux_sym_9938 (aux_lem_7335 m) hx))
theorem aux_sym_9247 {A B Z E : aux_sym_5046 D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem mvpoly_eval_eq_zero_of_poly_lem_3 (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem aux_lem_32371 (m : γ ∈ D.aux_sym_5807 3) : aux_sym_9710 D (aux_sym_5088 γ) := (H.el D).2.2.1 γ m
theorem aux_sym_5026 (q : aux_sym_9710 D a) : aux_sym_10665.aux_sym_4497 D (aux_sym_4062 a) := ((H.el D).2.1 a q).2.1
theorem aux_sym_5811 (m : f ∈ D.aux_sym_4913) (hx : x ∈ D.X) : complexEventuallyNhdsDef_25 D f x := (H.it D f).1.1 m.1 x hx
theorem aux_sym_4622 (m : f ∈ D.aux_sym_4913) (m' : g ∈ D.aux_sym_4913) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ aux_lem_29820 isPreconnected_connectedComponentIn (fun _ h => ⟨aux_sym_5811 H m h, aux_sym_5811 H m' h⟩) y hy e
theorem aux_sym_472 {ι : Type} [Finite ι] {f : ι → aux_sym_6710 D} (h : ∀ i, aux_sym_9784 D k (f i)) : ∃ Γ : Subgroup (aux_sym_5527 D.n),
    Γ.relIndex (D.aux_sym_5807 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ k (f i) x = f i x := by
  let Γ : Subgroup (aux_sym_5527 D.n) :=
    { carrier := {γ | γ ∈ D.aux_sym_5807 3 ∧ ∀ i, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [aux_sym_2962.K.aux_eq_lem_1690, L.aux_eq_lem_9070, aux_sym_2962.K.aux_lem_31686 H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (aux_sym_7718 H.cn b.1 hx).symm.trans ((aux_eq_lem_7091 (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (aux_eq_lem_7091 (a.2 i) (inv_mem a.1) hx).symm.trans (aux_eq_lem_14531 H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => aux_sym_10665.aux_sym_120 D γ k (f i) y) '' D.aux_sym_5807 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (aux_sym_7718 H.cn q'.out.2 hx).symm.trans ((aux_eq_lem_7091 (g := aux_sym_10665.aux_sym_120 D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using aux_eq_lem_14531 H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem aux_sym_10603 (j : K.J c k f f') : complexEventuallyNhdsDef_25 D f c.y ∧ complexEventuallyNhdsDef_25 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.aux_sym_7353 D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem aux_lem_11087 (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (nhds_iff_lem K H.aux_sym_7353 (((aux_sym_10603 H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : aux_sym_8668 D) (h : d.y = c.y') : ∃ u : aux_sym_8668 D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, -, h_step_45198, h_step_16111⟩ := (H.aux_sym_7353 D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, aux_sym_5719, -, aux_sym_3314, v6⟩ := (H.aux_sym_7353 D K u).2.2.2.2.2.2.2.1 d' (aux_sym_6691.trans aux_sym_10939.symm)
  have ev : v = c := aux_eq_lem_16653 K (by rw [v1, u1, aux_sym_8407]; ext z; simp) (v2.trans aux_sym_8753) (v3.trans (aux_sym_5404.trans h)) (by
    rw [aux_sym_5719, aux_sym_9087, aux_sym_8407, u4, ← aux_decl_78, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.aux_sym_7353 D K c).1 (d.σ.injective (by
      rw [aux_sym_3314, aux_sym_8407, map_mul, RingEquiv.apply_symm_apply, h_step_45198, mul_assoc, mul_comm (K.lam d), aux_sym_7089, mul_one]))
  exact ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((aux_sym_4226 _ _ _).1 j), fun i => h_step_16111 _ _ _ _ i j⟩⟩
theorem mk (c : aux_sym_8668 D) (a : N.AuxNs120 D h) (hy : y ∈ D.X) (t : N.complexDef_122 D h y y') {l : ℂ} (aux_sym_7933 : l ≠ 0) : ∃ d : aux_sym_8668 D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', complexEventuallyNhdsDef_25 D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • aux_decl_659 D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, aux_sym_6133⟩ := (H.aux_sym_7353 D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : aux_sym_8668 D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 aux_sym_7933, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) aux_sym_6133).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.aux_sym_7353 D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem aux_eq_lem_14837 (q : aux_sym_9710 D a) (hx : x ∈ D.X) : aux_decl_659 D (aux_decl_38 D a) k f x = aux_sym_120 D (aux_sym_4062 a) k f x :=
  congrArg (f · / _) (H.aux_sym_822 D K _ (AuxNs2466.aux_lem_29022 (aux_sym_5026 H q).1) x hx _ (AuxNs2466.aux_lem_2154 ((aux_sym_5026 H q).2 x hx))).1
theorem aux_sym_8472 (c : aux_sym_8668 D) (q : aux_sym_9710 D a) (hy : y ∈ D.X) : ∃ m : aux_sym_8668 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = aux_sym_4062 a *ᵥ y ∧ m.h = aux_decl_38 D a ∧
    K.lam m = 1 ∧ ∀ k f, complexEventuallyNhdsDef_25 D f (aux_sym_4062 a *ᵥ y) → K.J m k (aux_sym_120 D (aux_sym_4062 a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (AuxNs2466.aux_lem_29022 (aux_sym_5026 H q).1) hy (AuxNs2466.aux_lem_2154 ((aux_sym_5026 H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (aux_eq_lem_14837 K H q hx).symm)⟩
omit K in
theorem aux_sym_119 (aux_sym_1889 : submoduleDef_111 D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.aux_sym_2 D e aux_sym_1889).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem aux_sym_8398 (c : aux_sym_8668 D) (aux_sym_1889 : submoduleDef_111 D e) (q : aux_sym_9710 D a) : aux_decl_38 D a * e.map ofReal = e.map ofReal * aux_decl_38 D a :=
  let ⟨_, a, _, _, d, _⟩ := aux_sym_8472 K H c q c.ok.1
  d ▸ aux_sym_119 H aux_sym_1889 a
theorem pre (q : aux_sym_9710 D a) (hy : y ∈ D.X) (e : d.y = aux_sym_4062 a *ᵥ y) : ∃ u : aux_sym_8668 D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * aux_decl_38 D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (aux_sym_120 D (aux_sym_4062 a) k f) f' := by
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723⟩ := aux_sym_8472 K H d q hy
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := comp K H m d (e.trans aux_sym_9946.symm)
  exact ⟨u, by rw [u1, m1]; rfl, aux_sym_8753.trans aux_sym_1112, aux_sym_10939, by rw [u4, aux_sym_3185, eq_of_ring_hom_complex_lem_24], by rw [h_step_45198, aux_sym_8362, map_one, one_mul],
    fun k f f' j => (h_step_16111 _ _ _ _ j).2 (aux_sym_4723 k f (e ▸ (aux_sym_10603 H j).1))⟩
theorem post (c : aux_sym_8668 D) (q : aux_sym_9710 D a) : ∃ u : aux_sym_8668 D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = aux_sym_4062 a *ᵥ c.y' ∧ u.h = aux_decl_38 D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.aux_sym_4913, K.J u k f f' ↔ K.J c k f (aux_sym_120 D (aux_sym_4062 a) k f') := by
  obtain ⟨m, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, -, aux_sym_4723⟩ := aux_sym_8472 K H c q c.ok.2.1
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, -, h_step_16111⟩ := comp K H c m aux_sym_1112
  exact ⟨u, by rw [u1, m1]; rfl, aux_sym_8753, aux_sym_10939.trans aux_sym_9946, by rw [u4, aux_sym_3185, m1]; rfl,
    fun k f f' p => h_step_16111 _ _ _ _ (aux_sym_4723 k f' (aux_sym_5811 H p (aux_sym_9946 ▸ m.ok.2.1)))⟩
theorem complex_iff_lem_89 (q : aux_sym_9710 D a) (s : d.σ = c.σ) (e : d.y = aux_sym_4062 a *ᵥ c.y) : ∃ T : aux_sym_8668 D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * aux_decl_38 D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (aux_sym_120 D (aux_sym_4062 a) k f) f'') := by
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := (H.aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, aux_sym_7625⟩ := comp K H c' u (aux_sym_8753.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, aux_sym_9222.trans aux_sym_10939, ?_, by
    rw [aux_sym_9739, u1, s, h_step_45198, mul_right_comm, aux_sym_6135, one_mul], fun k f f' f'' j => (aux_sym_7625 _ _ _ _ (h_step_16111 _ _ _ j)).trans (aux_sym_1912 _ _ _).symm⟩
  rw [aux_sym_8421, u4, aux_sym_6438, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : AuxStruct50 3 k θ)
include B
theorem complex_iff_lem_26 (aux_sym_1889 : submoduleDef_111 D e) (aux_sym_7980 : K.aux_sym_733 c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (aux_sym_1282 : K.aux_sym_733 d k η θ) : ∃ β ∈ D.aux_sym_5807 3,
    d.y' = aux_sym_47 β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = aux_sym_364 D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (aux_sym_10665.aux_sym_120 D β w f')) := by
  obtain ⟨c', a1, a2, a3, aux_sym_6438, -, aux_sym_1912⟩ := (H.aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨d', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -, aux_sym_4226⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, aux_sym_838⟩ := H.un D K k r θ B e c' d' η aux_sym_1889 (fun i => (aux_sym_1912 _ _ _).1 (aux_sym_7980 i)) (by rw [a1, aux_sym_8407, s])
    (by rw [a3, aux_sym_5404, p]) fun i => (aux_sym_4226 _ _ _).1 (aux_sym_1282 i)
  refine ⟨β, m, by rw [← a2, ← aux_sym_6691, p1], fun z => aux_sym_9247 c.ok.2.2.1.1 d.ok.2.2.1.1 (aux_sym_119 H aux_sym_1889 z) ?_, ?_⟩
  · rw [aux_sym_6438, aux_sym_9087, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [aux_sym_1912, aux_sym_4226, aux_sym_838]
include K in
theorem aux_lem_6940 (v : k ∣ w) (m : aux_sym_9784 D w f) (q : aux_sym_9710 D a) : aux_sym_9784 D w (aux_sym_120 D (aux_sym_4062 a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem aux_lem_3627 (i : Fin r) : aux_sym_9784 D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => aux_eq_lem_11283 H.cn (B.2.2.1 i) m y.2)⟩
theorem up (aux_sym_7980 : K.aux_sym_733 c k θ θ) (t : ∀ x ∈ D.X, ∃ d, aux_sym_6738 K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → aux_sym_6710 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, aux_sym_9784 D (w i) (f i)) : ∃ f' : ι → aux_sym_6710 D, (∀ i, aux_sym_9784 D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, aux_sym_6738 K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.aux_sym_4565 D K k r θ B c θ D.X ι j f aux_lem_29820 (H.aux_sym_3452 D _ c.ok.1).2.1 t c.ok.2.1 aux_sym_7980 m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, aux_sym_1403, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((aux_sym_1403 i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (aux_sym_10603 H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, aux_sym_5663⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert mvpoly_eval_eq_zero_of_poly_lem_3 (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (aux_sym_10603 H (aux_sym_5663 i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (aux_sym_10603 H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem aux_decl_44 (aux_sym_7980 : K.aux_sym_733 c k θ θ) (t : aux_sym_953 c.σ (K.aux_sym_733 · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → aux_sym_6710 D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, aux_sym_9784 D (w i) (f' i)) : ∃ f : ι → aux_sym_6710 D, (∀ i, aux_sym_9784 D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : aux_sym_8668 D, d.σ = c.σ ∧ d.y = x ∧ K.aux_sym_733 d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, aux_sym_1912⟩ := (H.aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (aux_sym_1912 _ _ _).1 (aux_sym_7980 i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', aux_sym_8407, -, aux_sym_5404, -, -, aux_sym_4226⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [aux_sym_8407, a1, d1], aux_sym_5404.trans d2, fun i => (aux_sym_4226 _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (aux_sym_1912 _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, aux_sym_5663⟩ := q x hx
  obtain ⟨d', aux_sym_8407, aux_sym_6691, -, -, -, aux_sym_4226⟩ := (H.aux_sym_7353 D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [aux_sym_8407, d1, a1]; rfl, aux_sym_6691.trans d2, fun i => (aux_sym_4226 _ _ _).1 (d3 i), fun i => (aux_sym_4226 _ _ _).1 (aux_sym_5663 i)⟩

end aux_sym_6671.aux_sym_2962.AuxStruct292
