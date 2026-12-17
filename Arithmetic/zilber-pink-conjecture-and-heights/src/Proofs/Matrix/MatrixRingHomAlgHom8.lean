import Proofs.Matrix.MatrixTraceSubmodule23
import Proofs.Matrix.MatrixLinearMapSubgroup2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MatrixRingHomNs6
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657
open aux_sym_10665 (aux_sym_4497)
variable {D : AuxStruct54} {K : AuxStruct76 D} {k w : ℕ} {f f' φ : aux_sym_6710 D} {c d : aux_sym_8668 D} {g : aux_sym_5046 D.n ℝ} {u m : aux_sym_5046 D.n ℂ} {x y z : aux_sym_3583 D.n ℝ}
  (cn : aux_sym_10665.auxDef_10560) (aux_sym_1524 : N.auxDef_11238) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef)

theorem aux_sym_10342 (h : y ∈ D.X) : N.complexDef_122 D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem aux_lem_5206 {e} (he : submoduleDef_111 D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.complexDef_122 D u x y) : N.complexDef_122 D m x y := by
  have : ∀ u : aux_sym_5046 D.n ℂ, u *ᵥ aux_sym_135 x = (u * e.map ofReal) *ᵥ aux_sym_135 x := fun u => by rw [← mulVec_mulVec, ← eq_of_matrix_lem_759, he.1 x hx]
  rwa [N.complexDef_122, this, ← h, ← this]
theorem aux_lem_33219 (a : aux_sym_4497 D g) : N.AuxNs120 D (g.map ofReal) := aux_lem_20448 ofRealHom a.1
section
include aux_sym_1524
theorem aux_lem_12298 (hx : x ∈ D.X) (a : N.AuxNs120 D u) (b : N.AuxNs120 D m) (t : N.complexDef_122 D u x y) : N.complexDef_122 D m y z ↔ N.complexDef_122 D (m * u) x z :=
  (((aux_sym_1524 D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem aux_lem_23535 (hx : x ∈ D.X) (a : N.AuxNs120 D u) (t : N.complexDef_122 D u x y) : N.complexDef_122 D u⁻¹ y x :=
  (aux_lem_12298 aux_sym_1524 hx a (aux_lem_19507 a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact aux_sym_10342 hx)
include cn aux_sym_822 K
theorem aux_eq_lem_9035 (hx : x ∈ D.X) (a : N.AuxNs120 D u) (b : N.AuxNs120 D m) (t : N.complexDef_122 D u x y) (t' : N.complexDef_122 D m y z) :
    aux_decl_659 D u w (aux_decl_659 D m w f) x = aux_decl_659 D (m * u) w f x := by
  rw [aux_decl_659, aux_decl_659, aux_decl_659, (aux_sym_822 D K u a x hx y t).1, (aux_sym_822 D K m b y t.1 z t').1,
    (aux_sym_822 D K _ (aux_lem_16729 b a) x hx z ((aux_lem_12298 aux_sym_1524 hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn aux_sym_822 K
theorem aux_eq_lem_6655 (a : aux_sym_4497 D g) (hx : x ∈ D.X) : aux_decl_659 D (g.map ofReal) w f x = aux_sym_120 D g w f x := by
  rw [aux_decl_659, (aux_sym_822 D K _ (aux_lem_33219 a) x hx _ (((cn D).2.1 g a).2 x hx)).1, aux_sym_120]
theorem eventually_nhds_mem_of_compact_lem (a : aux_sym_4497 D g) {T W} (t : IsCompact T) (aux_sym_4382 : T ⊆ D.X) (o : AuxNs231 D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.AuxNs120 D m → ∀ x ∈ T, N.complexDef_122 D m x (aux_sym_192 D m x) ∧ aux_sym_192 D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.AuxNs120 D m → N.complexDef_122 D m x (aux_sym_192 D m x) ∧ aux_sym_192 D m x ∈ W)
    fun y hy => by
      have := (aux_sym_822 D K _ (aux_lem_33219 a) y (aux_sym_4382 hy) _ (((cn D).2.1 g a).2 y (aux_sym_4382 hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (aux_sym_4382 hx) b
end
include aux_sym_822 K in
theorem aux_lem_31987 (a : N.AuxNs120 D u) (hx : x ∈ D.X) (t : N.complexDef_122 D u x y) {P : aux_sym_3583 D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.complexDef_122 D u z (aux_sym_192 D u z) ∧ P (aux_sym_192 D u z) :=
  ((aux_sym_822 D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include aux_sym_7353
theorem aux_sym_1952 (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((aux_sym_7353 D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem aux_sym_5811 (h : K.J d k f f') : complexEventuallyNhdsDef_25 D f' d.y' := ((aux_sym_7353 D K d).2.2.2.1 k f f' h).2.1
theorem aux_sym_62 (d : aux_sym_8668 D) (a : N.AuxNs120 D u) (hx : x ∈ D.X) (t : N.complexDef_122 D u x y) : ∃ e : aux_sym_8668 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, complexEventuallyNhdsDef_25 D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] aux_decl_659 D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, aux_sym_6595⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, aux_sym_6595, fun w f h φ k => (((aux_sym_7353 D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [aux_sym_6595, one_pow, one_smul]⟩⟩
theorem post (d : aux_sym_8668 D) (a : N.AuxNs120 D u) (hx : x ∈ D.X) (t : N.complexDef_122 D u x d.y') : ∃ e : aux_sym_8668 D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (aux_decl_659 D u w f') := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, -, -, aux_sym_9087⟩ := aux_sym_62 (K := K) aux_sym_7353 d a hx t
  obtain ⟨c, c1, c2, aux_sym_10146, -, -, aux_sym_10046⟩ := (aux_sym_7353 D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, aux_sym_7858, -, -, -, aux_sym_755⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.1 c (c2.trans aux_sym_5404)
  exact ⟨e, by rw [e1, c1, aux_sym_8407]; rfl, e2, aux_sym_7858.trans (aux_sym_10146.trans aux_sym_6691), fun w f f' h =>
    aux_sym_755 w _ _ _ h ((aux_sym_10046 w _ _).1 (aux_sym_9087 w f' (aux_sym_5811 aux_sym_7353 h) _ .rfl))⟩
include cn aux_sym_822
theorem pre (d : aux_sym_8668 D) {a : aux_sym_5046 D.n ℚ} (r : aux_sym_4497 D (aux_sym_4062 a)) (hx : x ∈ D.X) (t : d.y = aux_sym_4062 a *ᵥ x) : ∃ e : aux_sym_8668 D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * aux_decl_38 D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (aux_sym_120 D (aux_sym_4062 a) w f) f' := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_sym_62 (K := K) aux_sym_7353 d (aux_lem_33219 r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755, -, aux_sym_6595, aux_sym_8197⟩ := (aux_sym_7353 D K b).2.2.2.2.2.2.2.1 d (t.trans aux_sym_5404.symm)
  refine ⟨e, by rw [e1, aux_sym_8407]; rfl, e2.trans aux_sym_6691, aux_sym_7858, ?_, by rw [aux_sym_6595, aux_sym_7089, map_one, one_mul], fun w f f' h => aux_sym_8197 w _ _ _
    (aux_sym_4226 w f (t ▸ ((aux_sym_7353 D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (aux_eq_lem_6655 (K := K) cn aux_sym_822 r hy).symm)) h⟩
  rw [aux_sym_755, aux_sym_9087]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem aux_sym_9805 {a : aux_sym_5046 D.n ℚ} (r : aux_sym_4497 D (aux_sym_4062 a)) (s : d.σ = c.σ) (t : d.y = aux_sym_4062 a *ᵥ c.y) : N.AuxNs120 D (d.h * aux_decl_38 D a * c.h⁻¹) ∧
    N.complexDef_122 D (d.h * aux_decl_38 D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (aux_sym_120 D (aux_sym_4062 a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] aux_decl_659 D (d.h * aux_decl_38 D a * c.h⁻¹) w f' := by
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := pre (K := K) cn aux_sym_822 aux_sym_7353 d r c.ok.1 t
  obtain ⟨i, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, aux_sym_9517⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, aux_sym_7858, aux_sym_755, -, aux_sym_6595, aux_sym_8197⟩ := (aux_sym_7353 D K i).2.2.2.2.2.2.2.1 b (aux_sym_6691.trans aux_sym_5959.symm)
  obtain ⟨aux_sym_9003, aux_sym_6212⟩ := (aux_sym_7353 D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, aux_sym_7635, aux_sym_8407, s]; exact c.σ.symm_trans_self)
  have aux_sym_2337 := e.ok.2.2.1
  rw [aux_sym_755, aux_sym_9087, aux_sym_6145, aux_sym_8407, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at aux_sym_9003 aux_sym_6212 aux_sym_2337
  rw [e2, aux_sym_7858, aux_sym_4725, aux_sym_5404] at aux_sym_9003 aux_sym_6212
  refine ⟨aux_sym_2337, aux_sym_9003, fun w f f' φ l h h' => ?_⟩
  have := ((aux_sym_6212 w φ f').1 (aux_sym_8197 w _ _ _ ((aux_sym_9517 w _ _).1 h') (aux_sym_4226 w f f' h))).2
  rwa [aux_sym_6595, aux_sym_7089, aux_sym_8407, s, mul_pow, l, ← mul_pow, aux_sym_8537, one_pow, one_smul] at this

include aux_sym_1524
theorem aux_sym_6944 (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_10829 : auxDef_4442) (rk : mvpolyPolyComplexDef_8) (aux_sym_10261 : matrixNhdsIUnionDef) (aux_sym_6691 : matrixCompactNormDef) (aux_sym_5862 : auxDef_6380) (ar : complexTendstoEventuallyDef) : eventuallyNhdsDef_8 := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := aux_sym_5862 D K k r θ B p cm
  obtain ⟨ρ', n1, aux_sym_6544⟩ := exists_between n0
  obtain ⟨o', m', aux_sym_1141, cp, -⟩ := aux_sym_6691 D p cm.1 ρ'
  obtain ⟨C, c1, c2, aux_sym_10146⟩ := cp ρ aux_sym_6544
  have o := (aux_sym_6691 D p cm.1 ρ).1
  have aux_sym_9199 := (m' n1).1
  have aux_sym_6786 := c2.trans aux_sym_10146
  obtain ⟨e, he, aux_sym_10896, -, -⟩ := aux_sym_2 D
  have aux_sym_5026 : ∀ {g}, aux_sym_9710 D g → aux_sym_4497 D (aux_sym_4062 g) := fun a => ((el D).2.1 _ a).2.1
  have aux_sym_6612 : ∀ i, aux_sym_9784 D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (aux_sym_2962.K.aux_sym_7843 cn (aux_sym_2962.K.aux_lem_27576 cn h) y.2).1
    rwa [show (aux_sym_7426 ℝ γ).map ofReal = aux_sym_10665.aux_sym_364 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have aux_sym_4713 : ∀ {w f g}, k ∣ w → aux_sym_9784 D w f → aux_sym_9710 D g → aux_sym_9784 D w (aux_sym_120 D (aux_sym_4062 g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → aux_sym_9784 D w f → ∀ᶠ σ in aux_sym_10648, ∀ x ∈ aux_sym_3452 D p ρ, complexEventuallyNhdsDef_25 D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ aux_sym_5811 aux_sym_7353 (b.2 ())
  have ty : ∀ q ∈ aux_sym_3452 D p ρ', Tendsto (fun σ => (d q σ).y') aux_sym_10648 (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.aux_sym_1319 q (aux_sym_6786 m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → (ℂ ≃+* ℂ) → aux_sym_5046 D.n ℂ, ∀ g q σ, (d (aux_sym_4062 g *ᵥ q) σ).h * aux_decl_38 D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, aux_sym_9710 D g → ∀ q ∈ aux_sym_3452 D p ρ', aux_sym_4062 g *ᵥ q ∈ aux_sym_3452 D p ρ' → Tendsto (μ g q) aux_sym_10648 (𝓝 (aux_decl_38 D g)) ∧
      (∀ᶠ σ in aux_sym_10648, N.AuxNs120 D (μ g q σ) ∧ N.complexDef_122 D (μ g q σ) (d q σ).y' (d (aux_sym_4062 g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → aux_sym_9784 D w f → ∀ᶠ σ in aux_sym_10648,
        S σ w (aux_sym_120 D (aux_sym_4062 g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] aux_decl_659 D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.aux_sym_1319 q (aux_sym_6786 m)).1.and (T.aux_sym_1319 _ (aux_sym_6786 m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (aux_sym_9805 (K := K) cn aux_sym_822 aux_sym_7353 (aux_sym_5026 a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.aux_sym_1319 _ (aux_sym_6786 m₁)).2.2.1.mul_const (aux_decl_38 D g)).mul (MatrixTraceNs8.aux_sym_8689 (T.aux_sym_1319 q (aux_sym_6786 m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f aux_sym_5336 aux_sym_5555 => (A.and (((T.aux_sym_1319 _ (aux_sym_6786 m₁)).2.2.2.1 w f aux_sym_5336 aux_sym_5555).and
      ((T.aux_sym_1319 q (aux_sym_6786 m)).2.2.2.1 w _ aux_sym_5336 (aux_sym_4713 aux_sym_5336 aux_sym_5555 a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := aux_sym_5336; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, aux_sym_9710 D g → aux_sym_4062 g *ᵥ p ∈ aux_sym_3452 D p ρ' → ∀ O ∈ 𝓝[D.X] (aux_sym_4062 g *ᵥ p), ∀ q ∈ aux_sym_3452 D p ρ', aux_sym_4062 g *ᵥ q ∈ aux_sym_3452 D p ρ' → ∀ᶠ σ in aux_sym_10648,
      ∀ᶠ x in 𝓝[D.X] p, (N.complexDef_122 D (μ g q σ) x (aux_sym_192 D (μ g q σ) x) ∧ aux_sym_192 D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (aux_sym_120 D (aux_sym_4062 g) k (θ · i)) x = aux_decl_659 D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have aux_sym_4077 := ((cn D).2.1 _ (aux_sym_5026 a)).1
    have aux_sym_741 : ∀ x, (aux_sym_4062 g)⁻¹ *ᵥ aux_sym_4062 g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (aux_sym_5026 a).1.1, one_mulVec]
    have aux_sym_599 := (aux_sym_6691 D _ (aux_sym_4077.2 p cm.1) ρ').1
    have pc := (aux_sym_10261 D p cm.1).2.2.1 _ (aux_sym_4077.2 p cm.1) ρ'
    rw [← aux_sym_1141 _ aux_sym_4077] at aux_sym_599 pc
    have h_step_45498 : AuxNs231 D (aux_sym_3452 D p ρ' ∩ (aux_sym_4062 g)⁻¹.mulVec '' aux_sym_3452 D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (aux_sym_599 x b.2).2⟩
    obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := t0 g a q m m₁
    filter_upwards [aux_sym_8753, eventually_all.2 fun i => aux_sym_10939 k _ dvd_rfl (aux_sym_6612 i), eventually_all.2 fun i => hl dvd_rfl (aux_sym_6612 i),
      eventually_all.2 fun i => hl dvd_rfl (aux_sym_4713 dvd_rfl (aux_sym_6612 i) a), (ty q m).eventually (h_step_45498 q ⟨m, _, m₁, aux_sym_741 q⟩).2,
      u1.eventually (eventually_nhds_mem_of_compact_lem (K := K) cn aux_sym_822 (aux_sym_5026 a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (aux_sym_4062 g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact aux_sym_4077.2 x (aux_sym_10146 b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show aux_sym_4062 g *ᵥ (aux_sym_4062 g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (aux_sym_5026 a).1.1, one_mulVec]; exact aux_sym_10146 b)),
      u1.eventually ((aux_sym_822 D K _ (aux_lem_33219 (aux_sym_5026 a)) p cm.1 _ (((cn D).2.1 _ (aux_sym_5026 a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 aux_sym_5719 aux_sym_3314 v6 h_step_35123
    filter_upwards [h_step_35123, (h_step_45498 p ⟨aux_sym_9199, _, mp, aux_sym_741 p⟩).2] with x aux_sym_3055 aux_sym_2416
    refine ⟨aux_sym_3055 v1.1, fun i => (aux_sym_10829 D _).2.2 _ _ h_step_45498 pc (fun y b => ⟨aux_sym_5719 i y (aux_sym_6786 b.1), ?_⟩) _ aux_sym_3314 (v2 i) aux_sym_2416⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((aux_sym_822 D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, aux_sym_9710 D g → ∀ q ∈ aux_sym_3452 D p ρ', aux_sym_4062 g *ᵥ q ∈ aux_sym_3452 D p ρ' → aux_sym_4062 g *ᵥ p ∈ aux_sym_3452 D p ρ' → ∀ᶠ σ in aux_sym_10648,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := (T.aux_sym_1319 _ (aux_sym_6786 mp)).2.2.2.2
    filter_upwards [aux_sym_6212, t1 g a mp O aux_sym_9003 q m m₁, t1 g a mp O aux_sym_9003 p aux_sym_9199 mp, (t0 g a q m m₁).2.1, (t0 g a p aux_sym_9199 mp).2.1] with σ v1 v2 v3 aux_sym_5719 aux_sym_3314
    have := ((aux_sym_8116 D e he).2.2.2 p cm.1).2 _ (aux_lem_16729 (aux_lem_19507 aux_sym_3314.1) aux_sym_5719.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x aux_sym_3055 aux_sym_2416 hx
      have aux_sym_7167 := pow_ne_zero k ((cn D).1 _ aux_sym_5719.1 x hx _ aux_sym_3055.1.1).1
      have aux_sym_4350 := pow_ne_zero k ((cn D).1 _ aux_sym_3314.1 x hx _ aux_sym_2416.1.1).1
      refine (aux_lem_12298 aux_sym_1524 hx aux_sym_5719.1 (aux_lem_19507 aux_sym_3314.1) aux_sym_3055.1.1).1 ?_
      rw [v1 _ aux_sym_3055.1.2 _ aux_sym_2416.1.2 ⟨_, div_ne_zero aux_sym_4350 aux_sym_7167, funext fun i => ((div_eq_iff aux_sym_4350).1 ((aux_sym_2416.2 i).symm.trans (aux_sym_3055.2 i))).trans (by
        rw [aux_decl_659, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact aux_lem_23535 aux_sym_1524 hx aux_sym_3314.1 aux_sym_2416.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) aux_sym_3314.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := ar D e _ aux_sym_10648 (fun q σ => (d q σ).h) p he cm _ (o' p aux_sym_9199).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.aux_sym_1319 q (aux_sym_6786 m)).2.2.1, by
      filter_upwards [(T.aux_sym_1319 q (aux_sym_6786 m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in aux_sym_10648, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (aux_sym_8116 D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (aux_sym_10896 i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at aux_sym_10939
  have aux_sym_9222 : ∀ q ∈ aux_sym_3452 D p ρ', D.aux_sym_3590 q → ∀ᶠ σ in aux_sym_10648, N.complexDef_122 D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p aux_sym_9199).2)).eventually_nhds
    obtain ⟨t, aux_sym_8421, aux_sym_9739⟩ := (((((continuous_exp_lem_8 (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← aux_sym_8511] at aux_sym_8421
    obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one aux_sym_9739.1 aux_sym_9739.2).ne' this
    obtain ⟨_, ⟨d1, aux_sym_6133⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((aux_sym_6212 O aux_sym_9003).and aux_sym_8421)
    obtain ⟨z, -, -, hz⟩ := d1 (aux_sym_5026 d2).1
    replace aux_sym_6133 := aux_sym_6133 ((aux_sym_5026 d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [aux_sym_8753, aux_sym_10939 δ d2 (o' _ aux_sym_6133).2, t2 δ d2 q m (d3.symm ▸ m) aux_sym_6133, k, ((MatrixTraceNs8.aux_sym_8689 u1).prodMk (ty q m)).eventually
      ((aux_sym_822 D K 1 ⟨by simp, by simp⟩ q c.1 q (aux_sym_10342 c.1)).2.1 O aux_sym_9003)] with σ v1 v2 v3 aux_sym_5719 aux_sym_3314
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ := aux_sym_3314 (aux_lem_19507 v1.1)
    have aux_sym_9490 := aux_lem_23535 aux_sym_1524 (d q σ).ok.2.1 (aux_lem_19507 v1.1) aux_sym_3055
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at aux_sym_9490
    have aux_sym_4648 := (aux_lem_12298 aux_sym_1524 aux_sym_3055.1 (aux_lem_33219 (aux_sym_5026 d2)) v1.1 (((cn D).2.1 _ (aux_sym_5026 d2)).2 _ aux_sym_3055.1)).2 (aux_lem_5206 he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) aux_sym_3055.1 ((aux_lem_12298 aux_sym_1524 aux_sym_3055.1 v1.1 aux_sym_5719.1 aux_sym_9490).1 aux_sym_5719.2))
    have h_step_39768 := (aux_sym_822 D K _ (aux_lem_19507 v1.1) _ (d q σ).ok.2.1 _ (aux_lem_23535 aux_sym_1524 ((aux_sym_5026 d2).2 _ aux_sym_3055.1) v1.1 aux_sym_4648)).1
    rwa [(hz _ aux_sym_2416 h_step_39768.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 aux_sym_9003) d3).symm] at aux_sym_9490
  have aux_sym_692 : ∀ᶠ σ in aux_sym_10648, ∀ x ∈ aux_sym_3452 D p ρ', N.complexDef_122 D (u σ) x (aux_sym_192 D (u σ) x) ∧ aux_sym_192 D (u σ) x ∈ aux_sym_3452 D p ρ := by
    have := eventually_nhds_mem_of_compact_lem (K := K) (g := 1) cn aux_sym_822 ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (aux_sym_10146 b).1) o fun x b => (one_mulVec x).symm ▸ aux_sym_10146 b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and aux_sym_8753).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have aux_sym_8421 : ∀ g, aux_sym_9710 D g → aux_sym_4062 g *ᵥ p ∈ aux_sym_3452 D p ρ' → ∀ w f, k ∣ w → aux_sym_9784 D w f → ∀ᶠ σ in aux_sym_10648, ∀ c : aux_sym_8668 D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (aux_decl_659 D (u σ) w f')) →
      K.J c w (aux_sym_120 D (aux_sym_4062 g) w f) (aux_sym_120 D (aux_sym_4062 g) w (aux_decl_659 D (u σ) w (S σ w f))) := fun g a m w f aux_sym_5336 aux_sym_5555 => by
    filter_upwards [aux_sym_8753, aux_sym_10939 g a (o' _ m).2, aux_sym_692, aux_sym_9222 p aux_sym_9199 cm, (t0 g a p aux_sym_9199 m).2.1, (t0 g a p aux_sym_9199 m).2.2 w f aux_sym_5336 aux_sym_5555,
      (T.aux_sym_1319 p (aux_sym_6786 aux_sym_9199)).2.2.2.1 w _ aux_sym_5336 (aux_sym_4713 aux_sym_5336 aux_sym_5555 a)] with σ v1 v2 v3 aux_sym_5719 aux_sym_3314 v6 h_step_35123 c c1 c2
    rw [aux_sym_1952 aux_sym_7353 (c2 _ _ _ h_step_35123), c1]
    filter_upwards [aux_lem_31987 (K := K) aux_sym_822 v1.1 cm.1 aux_sym_5719 (v6.and (aux_lem_31987 (K := K) aux_sym_822 aux_sym_3314.1 aux_sym_5719.1 aux_sym_3314.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (aux_sym_5026 a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x aux_sym_3055 aux_sym_2416 hx
    have := ((aux_sym_8116 D e he).2.2.2 x hx).1 _ _ v2
    rw [← aux_eq_lem_6655 (K := K) cn aux_sym_822 (aux_sym_5026 a) hx, aux_eq_lem_9035 (K := K) cn aux_sym_1524 aux_sym_822 hx (aux_lem_33219 (aux_sym_5026 a)) v1.1 (((cn D).2.1 _ (aux_sym_5026 a)).2 x hx) (v3 _ aux_sym_2416).1, aux_decl_659,
      aux_sym_3055.2.1, ← aux_decl_659, aux_eq_lem_9035 (K := K) cn aux_sym_1524 aux_sym_822 hx v1.1 aux_sym_3314.1 aux_sym_3055.1 aux_sym_3055.2.2.1, aux_decl_659, aux_decl_659, this.1, this.2]
    rfl
  refine ⟨_, (o' p aux_sym_9199).2, fun ι _ j f 𝒢 hf fg hg Q aux_sym_7971 aux_sym_8277 hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ aux_sym_3452 D p ρ' ∧ D.aux_sym_3590 q := Set.forall_mem_insert.2 ⟨⟨aux_sym_9199, cm⟩, fun q b => ⟨aux_sym_7971 b, hq q b⟩⟩
  filter_upwards [aux_sym_8753, aux_sym_692, T.all ι j f hf, (eventually_all_finite (aux_sym_8277.insert p)).2 fun q b => ((aux_sym_9222 q (iq q b).1 (iq q b).2).and
      (T.aux_sym_1319 q (aux_sym_6786 (iq q b).1)).1).and ((eventually_all.2 fun i => (T.aux_sym_1319 q (aux_sym_6786 (iq q b).1)).2.2.2.1 k _ dvd_rfl (aux_sym_6612 i)).and
        (eventually_all.2 fun i => (T.aux_sym_1319 q (aux_sym_6786 (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => aux_sym_8421 g (hg g b).1 (hg g b).2 k _ dvd_rfl (aux_sym_6612 i)).and
      (eventually_all.2 fun i => aux_sym_8421 g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 aux_sym_5719 aux_sym_3314
  refine ⟨fun y i => aux_decl_659 D (u σ) k (S σ k (θ · i)) y, fun i => aux_decl_659 D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩, aux_sym_4648, h_step_39768⟩ := aux_sym_5719 x b
    obtain ⟨c, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := post (K := K) aux_sym_7353 (d x σ) v1.1 hx.1 aux_sym_3055
    refine ⟨c, ⟨aux_sym_5336.trans aux_sym_2416, aux_sym_3657, fun i => aux_sym_9236 _ _ _ (aux_sym_4648 i)⟩, fun _ => aux_sym_5555.trans aux_sym_9490, fun i => aux_sym_9236 _ _ _ (h_step_39768 i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (aux_sym_3314 g a).1 i c aux_sym_3657 aux_sym_9236, fun i => (aux_sym_3314 g a).2 i c aux_sym_3657 aux_sym_9236⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, aux_sym_6438⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, aux_sym_10146, aux_sym_10046⟩ := post (K := K) aux_sym_7353 a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, aux_sym_10146, fun i => aux_sym_10046 _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => aux_sym_10046 _ _ _ (aux_sym_6438 i),
      fun z => absurd (.inl z) b⟩

end aux_sym_6671.aux_sym_2962.MatrixRingHomNs6
