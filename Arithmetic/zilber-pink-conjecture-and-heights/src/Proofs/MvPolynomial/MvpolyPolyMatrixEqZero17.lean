import Proofs.MvPolynomial.MvpolyPolyMatrix214
import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.Matrix.MatrixDetTrace45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5424
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open aux_sym_10665 (aux_sym_4497)
variable {D : AuxStruct54} {K : AuxStruct76 D} {k r : ℕ} {θ θ' θ₁ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {f f' φ φ' : aux_sym_6710 D} {c d : aux_sym_8668 D} {g : aux_sym_5046 D.n ℝ}
  {x x' : aux_sym_3583 D.n ℝ} {S T : Set (aux_sym_3583 D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem aux_sym_4440 (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem aux_sym_229 {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem aux_lem_1768 (a : AuxNs231 D S) (b : AuxNs231 D T) : AuxNs231 D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem aux_lem_29820 : AuxNs231 D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem aux_subset_lem_159 {s t : ℝ} (h : s ≤ t) : aux_sym_3452 D x s ⊆ aux_sym_3452 D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem nhds_lem_10 (a : aux_sym_4497 D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : aux_sym_120 D g k f =ᶠ[𝓝[D.X] x] aux_sym_120 D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.aux_sym_9256 (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def AuxNs149 : Prop := ∀ x ∈ S, ∃ d, aux_sym_6738 K k θ θ' σ x d

variable (cn : aux_sym_10665.auxDef_10560) (aux_sym_7353 : mvpolyTraceRingHomDef) (aux_sym_822 : aux_sym_7375) (aux_sym_10829 : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (aux_sym_4565 : auxDef_10205) (aux_sym_10261 : matrixNhdsIUnionDef) (aux_sym_6691 : matrixCompactNormDef)
include cn in
theorem aux_decl_336 (a : aux_sym_4497 D g) : EqOn (aux_sym_120 D g⁻¹ k (aux_sym_120 D g k f)) f D.X := fun y hy => by
  rw [aux_sym_2962.K.aux_eq_lem_12420 cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, aux_sym_2962.K.aux_lem_31686 cn hy]
include cn in
theorem aux_sym_5170 (B : AuxStruct50 3 k θ) (i : Fin r) : aux_sym_9784 D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.aux_sym_9256 · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_27576 cn h) y.2).1)⟩
include cn in
theorem norm_le_lem_140 (G : aux_sym_5046 D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.aux_sym_9256 G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : aux_sym_3583 D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul aux_sym_10665.P.aux_lem_23687).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem aux_decl_1005 (K : AuxStruct76 D) (B : AuxStruct50 3 k θ) {w : ℕ} (e : k ∣ w) (h : aux_sym_9784 D w f) {a : aux_sym_5046 D.n ℚ} (q : aux_sym_9710 D a) : aux_sym_9784 D w (aux_sym_120 D (aux_sym_4062 a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include aux_sym_4565 in
theorem lift (B : AuxStruct50 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → aux_sym_6710 D) (o : AuxNs231 D S) (t : ContractibleSpace S)
    (a : AuxNs149 K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.aux_sym_733 c k θ θ') (h : ∀ i, k ∣ w i ∧ aux_sym_9784 D (w i) (F i)) : ∃ F' : ι → aux_sym_6710 D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, aux_sym_6738 K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact aux_sym_4565 D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include aux_sym_7353
theorem aux_sym_1952 (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((aux_sym_7353 D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem aux_sym_5811 (h : K.J d k f f') : complexEventuallyNhdsDef_25 D f' d.y' := ((aux_sym_7353 D K d).2.2.2.1 k f f' h).2.1
theorem aux_sym_6436 (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((aux_sym_1952 aux_sym_7353 ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem aux_sym_10170 (h : K.J d k f f') (o : AuxNs231 D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (aux_sym_1952 aux_sym_7353 h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem aux_sym_6738.aux_decl_314 (h : aux_sym_6738 K k θ θ' σ x d) (o : AuxNs231 D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : aux_sym_6738 K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => aux_sym_10170 aux_sym_7353 (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem AuxNs149.aux_sym_5811 (a : AuxNs149 K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, complexEventuallyNhdsDef_25 D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ AuxNs5424.aux_sym_5811 aux_sym_7353 (e.2.2 i)
include aux_sym_10829 in
theorem of_nhds_lem_4 (o : AuxNs231 D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : AuxNs149 K k θ θ' S σ) (b : AuxNs149 K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (aux_sym_10829 D _).2.2 _ _ o p (fun y u => ⟨a.aux_sym_5811 aux_sym_7353 i y u.1, b.aux_sym_5811 aux_sym_7353 i y u.2⟩) x m (e i) z
include rk in
theorem int (B : AuxStruct50 3 k θ) {j : ℕ} (h : aux_sym_9784 D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', aux_sym_6738 K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ aux_sym_10665.P.aux_sym_4150
  obtain ⟨C, c0, hC⟩ := aux_sym_4440 _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((aux_sym_7353 D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((aux_sym_7353 D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn aux_sym_822
theorem aux_sym_79 (a : aux_sym_4497 D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : aux_sym_8668 D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (aux_sym_120 D g k f) (aux_sym_120 D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : aux_sym_8668 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, complexEventuallyNhdsDef_25 D f (g *ᵥ x) → K.J e k (aux_sym_120 D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 _ (aux_sym_10665.G.aux_sym_4497.c a) x m _ (t x m)
      refine ⟨e, e1, e2, aux_sym_7858, fun k f h => (((aux_sym_7353 D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨aux_sym_7858 ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [aux_sym_6595, one_pow, one_smul, aux_sym_755, aux_decl_659, (aux_sym_822 D K _ (aux_sym_10665.G.aux_sym_4497.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, aux_sym_838, aux_sym_2364⟩ := u x m
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := u x' m'
  obtain ⟨q', s1, s2, aux_sym_7098, -, -, aux_sym_9858⟩ := (aux_sym_7353 D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, aux_sym_5719⟩ := (aux_sym_7353 D K p).2.2.2.2.2.2.2.1 d (e.symm.trans aux_sym_838.symm)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, -, -, -, aux_sym_4648⟩ := (aux_sym_7353 D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, aux_sym_4257, v3, e'])
  exact ⟨w, by rw [aux_sym_3055, v1, s1, p1, aux_sym_1323]; rfl, by rw [aux_sym_2416, v2, p2], by rw [aux_sym_9490, aux_sym_7098, aux_sym_1492], fun k f f' h =>
    aux_sym_4648 _ _ _ _ (aux_sym_5719 _ _ _ _ (aux_sym_2364 k f (e ▸ ((aux_sym_7353 D K d).2.2.2.1 k f f' h).1)) h) ((aux_sym_9858 _ _ _).1 (aux_sym_9620 k f' (e' ▸ aux_sym_5811 aux_sym_7353 h)))⟩
theorem aux_sym_1141 (a : aux_sym_4497 D g) (d : aux_sym_8668 D) : ∃ d' : aux_sym_8668 D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (aux_sym_120 D g k f) f' → K.J d' k f (aux_sym_120 D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (aux_sym_79 cn aux_sym_7353 aux_sym_822 ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => aux_sym_6436 aux_sym_7353 (e.2.2.2 k _ _ h) (aux_decl_336 cn a)⟩
theorem aux_sym_8119 (a : aux_sym_4497 D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : complexEventuallyNhdsDef_25 D (aux_sym_120 D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := aux_sym_79 (K := K) (d := d) cn aux_sym_7353 aux_sym_822 a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact aux_sym_5811 aux_sym_7353 (t _ _ _ h)
include aux_sym_10829 rk aux_sym_4565 aux_sym_10261 aux_sym_6691
theorem aux_sym_302 (B : AuxStruct50 3 k θ) {ρ : ℝ} {𝒜 : Set (aux_sym_5046 D.n ℚ)} (n : D.n < ρ) (aux_sym_4494 : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.aux_sym_733 c k θ θ')
    (A : ∀ a ∈ 𝒜, aux_sym_9710 D a ∧ aux_sym_4062 a *ᵥ c.y' ∈ aux_sym_3452 D c.y' ρ ∧ K.aux_sym_733 c k (complexDef_94 D a k θ) (complexDef_94 D a k θ')) (o : AuxNs149 K k θ θ' (aux_sym_3452 D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (aux_sym_3452 D c.y' ρ) ∧ AuxNs149 K k θ θ₂ (⋃ a ∈ 𝒜, (aux_sym_4062 a).mulVec '' aux_sym_3452 D c.y' ρ) c.σ := by
  have := aux_sym_4494.to_subtype
  have p := c.ok.2.1
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, -, aux_sym_4882, -⟩ := aux_sym_6691 D _ p ρ
  have aux_sym_5026 := fun a : 𝒜 => aux_sym_2962.K.aux_lem_963 (A a a.2).1.1
  have op := fun a : 𝒜 => aux_sym_6691 D _ ((aux_sym_5026 a).2 _ p) ρ
  obtain ⟨φ, h_step_7997, h_step_48764⟩ := lift aux_sym_4565 B (fun _ : 𝒜 × Fin r => k) (fun t => aux_sym_120 D (aux_sym_4062 t.1.1) k (θ · t.2)) aux_sym_9003 (aux_sym_6212 n).2 o (aux_sym_6212 n).1 j
    fun t => ⟨dvd_rfl, aux_decl_1005 rk K B dvd_rfl (aux_sym_5170 cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, AuxNs149 K k θ (fun x i => aux_sym_120 D (aux_sym_4062 a.1)⁻¹ k (φ (a, i)) x) (aux_sym_3452 D (aux_sym_4062 a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (aux_sym_2337 _ (aux_sym_5026 a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := h_step_48764 y q
    obtain ⟨e, e1, -, e2, aux_sym_7858⟩ := aux_sym_1141 (K := K) cn aux_sym_7353 aux_sym_822 (aux_sym_5026 a) d
    exact ⟨e, e1.trans d1, e2, fun i => aux_sym_7858 _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => of_nhds_lem_4 aux_sym_7353 aux_sym_10829 (aux_lem_1768 (op a).1 aux_sym_9003) ((aux_sym_10261 D _ ((aux_sym_5026 a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (nhds_lem_10 ((cn D).2.1 _ (aux_sym_5026 a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (aux_sym_5026 a).1.1, one_mulVec]
      exact (aux_sym_1952 aux_sym_7353 (h_step_7997 (a, i))).1 ((A a a.2).2.2 i))).trans ((aux_decl_336 cn (aux_sym_5026 a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (aux_sym_4882 _ ((aux_sym_5026 a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (aux_lem_1768 (op a).1 aux_sym_9003 _ ⟨pm a, (aux_sym_6212 n).1⟩).2
  obtain ⟨ψ, e⟩ := aux_sym_229 fun a b : 𝒜 => of_nhds_lem_4 aux_sym_7353 aux_sym_10829 (aux_lem_1768 (op a).1 (op b).1) ((aux_sym_10261 D _ ((aux_sym_5026 a).2 _ p)).2.2.1 _ ((aux_sym_5026 b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ aux_sym_3452 D (aux_sym_4062 (1 : aux_sym_5046 D.n ℚ) *ᵥ c.y') ρ := by rwa [L.aux_eq_lem_4667, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (aux_sym_2337 _ (aux_sym_5026 ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => aux_sym_6738.aux_decl_314 aux_sym_7353 z (op _).1 this (e ⟨a, q⟩)

theorem aux_sym_8751 : matrixIUnionDef := fun D K k r θ B c θ' r₀ l 𝒜 n l1 aux_sym_4494 one j A aux_sym_3836 o => by
  have p := c.ok.2.1
  have aux_sym_6612 : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left aux_sym_6612.le (one_le_pow₀ l1.le)
  have op := fun ρ => (aux_sym_6691 D _ p ρ).1
  have p0 := ((aux_sym_6691 D _ p r₀).2.1 n).1
  have aux_sym_5026 := fun a q => aux_sym_2962.K.aux_lem_963 (A a q).1.1
  have aux_sym_4775 : ∀ {θ₁}, EqOn θ₁ θ' (aux_sym_3452 D c.y' r₀) → K.aux_sym_733 c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.aux_sym_733 c k (complexDef_94 D a k θ) (complexDef_94 D a k θ₁) := fun e =>
    ⟨(aux_sym_6738.aux_decl_314 aux_sym_7353 ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (aux_sym_1952 aux_sym_7353 ((A a q).2.2 i)).2 (nhds_lem_10 (aux_sym_5026 a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (aux_sym_3452 D c.y' r₀) ∧ AuxNs149 K k θ θ₁ (aux_sym_3452 D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := aux_sym_302 cn aux_sym_7353 aux_sym_822 aux_sym_10829 rk aux_sym_4565 aux_sym_10261 aux_sym_6691 B (n.trans_le (le m)) aux_sym_4494 one (aux_sym_4775 a).1
        (fun x q => ⟨(A x q).1, aux_subset_lem_159 (le m) (A x q).2.1, (aux_sym_4775 a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (aux_subset_lem_159 (le m))).trans a, fun x q => v x (aux_sym_3836 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := aux_sym_229 fun a b => of_nhds_lem_4 aux_sym_7353 aux_sym_10829 (aux_lem_1768 (op _) (op _)) (by
    have := (aux_sym_10261 D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : aux_sym_3452 D _ _ = aux_sym_3452 D _ _ ∩ aux_sym_3452 D _ _) ▸ this)
    (t2 a) (t2 b) ⟨aux_subset_lem_159 (le a) p0, aux_subset_lem_159 (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (aux_sym_6691 D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ aux_sym_3452 D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, aux_subset_lem_159 (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le aux_sym_6612.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ aux_sym_6612.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : AuxNs149 K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => aux_sym_6738.aux_decl_314 aux_sym_7353 u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (aux_sym_3452 D c.y' r₀) := ((e 0).mono (aux_subset_lem_159 (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (aux_sym_4062 a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite aux_sym_4494).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have aux_sym_4713 := aux_decl_1005 rk K B dvd_rfl (aux_sym_5170 cn B i) (A a q).1
    obtain ⟨φ, h_step_7997, h_step_48764⟩ := lift aux_sym_4565 B (fun _ : Unit => k) _ aux_lem_29820 (aux_sym_10261 D _ p).2.1 ok p (aux_sym_4775 e0).1 fun _ => ⟨dvd_rfl, aux_sym_4713⟩
    have := (aux_sym_10829 D _).2.2 _ _ aux_lem_29820 isPreconnected_connectedComponentIn (fun y z => ⟨(h_step_48764 y z).elim fun d u => u.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (u.2 ()),
      (ok _ ((aux_sym_5026 a q).2 y z)).elim fun d u => aux_sym_8119 cn aux_sym_7353 aux_sym_822 (aux_sym_5026 a q) z u.2.1 (u.2.2 i)⟩) _ p ((aux_sym_1952 aux_sym_7353 (h_step_7997 ())).1 ((aux_sym_4775 e0).2 a q i))
    obtain ⟨F, aux_sym_1305, hF⟩ := int (K := K) (j := 1) aux_sym_7353 rk B (by rw [mul_one]; exact aux_sym_4713) c.σ
    obtain ⟨G, hG⟩ := norm_le_lem_140 cn ((aux_sym_4062 a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := h_step_48764 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, aux_sym_120, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_5026 a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, aux_sym_10146⟩ := (aux_sym_6691 D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((aux_sym_10829 D _).2.1 y (aux_sym_10146 z).1 (ok.aux_sym_5811 aux_sym_7353 i y (aux_sym_10146 z).1)).1.mono fun _ z => (aux_sym_10146 z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have aux_sym_8744 : ∀ m : ℕ, ∀ y ∈ aux_sym_3452 D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (aux_sym_3836 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (aux_sym_4062 a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(aux_sym_10829 D _).1.2 (ok.aux_sym_5811 aux_sym_7353 i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((aux_sym_8744 _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end aux_sym_6671.aux_sym_2962.AuxNs5424
