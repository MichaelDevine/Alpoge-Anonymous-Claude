import Proofs.MvPolynomial.MvpolyPolySubmodule44
import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq3
import Proofs.Derivation.DerivationPolyMatrixDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq11
import Proofs.Matrix.MatrixSubmoduleLinearMapEq66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.AuxNs1142
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.aux_sym_67.B Filter
open aux_sym_6671.aux_sym_67.G (aux_sym_10496 aux_decl_241 mk aux_sym_6249 eq_of_complex_lem_899 aux_mem_lem_1173)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_8271 aux_sym_4150)
open aux_sym_6671.aux_sym_2902.Ab (aux_sym_53 lam)
open aux_sym_6671.AuxNs6506 (aeval_eq_of_mvpoly_lem_43)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D D₁ : AuxStruct54} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : aux_sym_3583 D.n ℝ} (l : Top.aux_sym_10258 D₁ D α z)
include l

open Complex in
theorem mem_of_complex_lem_197 (Y : aux_sym_10496) {f : aux_sym_3583 D.n ℝ → ℂ} (k : f ∈ D.aux_sym_4913) : (fun y => f (aux_sym_4062 α *ᵥ y + z)) ∈ D₁.aux_sym_4913 := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.aux_sym_1771 D₁) (Y.aux_sym_1771 D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, aux_sym_4062 α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (aux_sym_4062 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c').1 o).comp (f := fun v => c'.cd (aux_sym_4062 α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := aux_sym_53 c' Y.hc Y.ce (m v h)
    have a1 : (aux_sym_4062 α).map ofReal * D₁.aux_sym_905 (c.pt v) = D.aux_sym_905 (aux_sym_4062 α *ᵥ c.pt v + z) * (aux_sym_4062 α).map ofReal := by
      rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, L.complex_eq_lem_106, L.complex_eq_lem_106]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((aux_sym_2902.AuxStruct26.aux_eq_lem_5764 l.lie _).trans (by
        rw [L.aux_sym_5935, Matrix.add_mul, l.aux_sym_5619.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (aux_sym_4062 α).map ofReal * D₁.pm (c.pt v) = D.pm (aux_sym_4062 α *ᵥ c.pt v + z) * (aux_sym_4062 α).map ofReal := by
      simp only [AuxStruct54.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize aux_sym_4062 α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (F.restrictScalars ℝ) _).comp
        (aux_sym_298.MvpolyMatrixNs34.analytic_lem Y.hc Y.ce aux_sym_4150 (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, aux_sym_1112, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.aux_sym_5420.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, aux_sym_1112, L.eq_of_matrix_lem_759, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖aux_sym_4062 α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.AuxNs2773 aux_sym_2902 in
theorem aux_sym_8744 (aux_sym_1033 : F.auxDef_6035) (pd : AuxNs217) (lp : aux_sym_7822) (aux_sym_2096 : auxDef_9101) (sp : aux_sym_2902.auxDef_11408) (aux_sym_4565 : auxDef_5371) (C : D.AuxNs171) (C₁ : D₁.AuxNs171) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) aux_sym_4014), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (aux_sym_4062 α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, aux_sym_9551⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, aux_sym_8744⟩ := (aux_sym_2096 D₁ D E e aux_sym_9551).1 U α
  have h_step_20628 := ((aux_sym_2096 D₁ D E e aux_sym_9551).2.2 U α G aux_sym_8744).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (aux_sym_1033 D₁).2.2 ⊤ D₁.y₀ ⟨aux_sym_4150, fun _ _ _ _ => trivial, L.aux_lem_29828⟩⟩
  obtain ⟨aux_sym_8320, aux_sym_1168⟩ := aux_lem_28711 l.lie l.aux_sym_5619 cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, aux_sym_3724⟩ := aux_sym_4565 D₁ D E e aux_sym_9551 C₁ C 3 U α G y₁ _ three_pos dvd_rfl aux_sym_1168 aux_sym_8744
  have sg : ∀ y y', aux_sym_2838 e (C₁.θ 3) (C.θ 3) (aux_sym_297 e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [aux_sym_2838, aux_eq_lem_9479, aux_eq_lem_11551]
  refine (aux_sym_124 (z := z) e lp aux_sym_9551 h_step_20628 y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(aux_sym_9551.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (aux_sym_2838 e (C₁.θ 3) (C.θ 3) (aux_sym_297 e x x'))).toLinearMap)).2 ?_ (aux_sym_3724 cm aux_sym_8320 n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, aux_sym_1492 d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective aux_sym_1323) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (aux_sym_4257 _ (aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨(aux_sym_9551.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [aux_lem_4899, h_step_20628, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : aux_sym_6157} (o : AuxNs895 T D) {C : D.AuxNs171} {M : ℕ} {m : T.aux_sym_6412}
theorem mem_of_complex_lem_123 (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ aux_sym_10006 D := by
  obtain ⟨N, g, d, rfl⟩ := T.aux_sym_8744 f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => eq_of_complex_lem_220 (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (aux_sym_10006 D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.aux_sym_10587 (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.aux_sym_4243 M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem aux_sym_6284 (aux_sym_5344 : aux_sym_67.auxDef_13838) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ aux_sym_4014) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := aux_exists_lem_479 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := aux_lem_20389 (aux_sym_7922.aux_sym_6640 D).choose_spec p t is aux_sym_5344 3 A three_pos dvd_rfl l
  simp only [aux_sym_7922.aux_sym_283, aux_sym_7922.aux_lem_7875] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (aux_mem_lem_2020 (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.aux_sym_5807 g).1 k).imp fun _ => And.imp_left fun s => aux_sym_2902.aux_sym_10111 t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem aux_sym_6455 (Y : aux_sym_10496) (aux_sym_4077 : aux_sym_67.complexEventuallyNhdsDef_7) (aux_sym_5344 : aux_sym_67.auxDef_13838) (pd : aux_sym_2902.AuxNs217) (lp : aux_sym_2902.aux_sym_7822) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (sp : aux_sym_2902.auxDef_11408) (aux_sym_4565 : aux_sym_2902.auxDef_5371) (aux_sym_8675 : polyRingHomComplexDef_4) :
    auxDef_3939 := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_step_39053 α z l
  obtain ⟨T', m', e, can, aux_sym_8675⟩ := aux_sym_8675 D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ h_step_39053
  obtain ⟨c, -⟩ := Y.aux_sym_1771 D₁
  haveI := aux_sym_67.G.aux_sym_94 Y (D := D₁)
  haveI := aux_sym_67.G.aux_sym_2804 c Y aux_sym_4077
  choose τ h_step_19898 using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (aux_mem_lem_2020 x)).1
  have aux_sym_6886 : ∀ {T D} (o : AuxNs895 T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have aux_sym_2765 : ∀ f, (fun y => T.ev (o.sec (aux_sym_4062 α *ᵥ y + z)) f) ∈ D₁.aux_sym_4913 := fun f => by simpa only [one_smul] using mem_of_complex_lem_197 l Y (mem_of_complex_lem_123 o 1 f)
  obtain ⟨S, s1, s2, aux_sym_7098⟩ : ∃ S : AuxStruct23 m m₁ (aux_decl_241 D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (aux_sym_4062 α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, aux_mem_lem_2020 x⟩, τ, _, fun x => (h_step_19898 x).symm, fun t y => ⟨Subtype.ext (aux_sym_6886 o₁ t y y.2), (inv_mul_eq_one.1 (aux_sym_7922.aux_sym_1362 (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((h_step_19898 _).trans (by rw [aux_sym_6886 o₁ t y y.2]))]))⟩, fun t f => (mk (mem_of_complex_lem_123 o₁ t f)).2,
      fun f => (mk (aux_sym_2765 f)).2, fun x₁ => ⟨_, (aux_sym_8744 l Y.aux_sym_1033 pd lp aux_sym_2096 sp aux_sym_4565 C C₁ (aux_mem_lem_2020 (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (aux_mem_lem_2020 x)).1).imp fun s q => ⟨_, ⟨_, ⟨aux_mem_lem_2020 x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (aux_sym_6284 aux_sym_5344 p t is x) (aux_sym_6284 aux_sym_5344 p₁ t₁ h_step_39053 x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (aux_sym_5578 m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← aeval_eq_of_mvpoly_lem_43 a]
          simp only [map_mul, MvPolynomial.aeval_rename, aux_sym_5578, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, aux_sym_6886 o₁ t y y.2, aux_sym_6886 o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, aux_sym_3389, N, W, ok, aux_sym_5928⟩ := S.AuxNs334
  choose ι n0 using fun y => m.aux_sym_1398 (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => aux_sym_6249 (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (aux_sym_8271 c).1 (aux_sym_2765 (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := aux_sym_7098 _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((aux_sym_8271 c).1 (aux_mem_lem_1173 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [eq_of_complex_lem_899 _ (c.bij.1 u r).1, ws, AuxStruct23.η, aux_sym_7098]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[aux_sym_4014] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.aux_sym_9676
  have ev : ∀ a j f, T.aux_sym_235 j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (aux_eq_lem_15515 d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.aux_sym_235 j f → aux_sym_10576 (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.aux_sym_235 j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((aux_sym_8675 _ _ (hm a j f d)).2 ⟨(aux_sym_8271 c).2 ((((hs a).pow j).mul ((aux_sym_8271 c).1 (aux_sym_2765 f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, eq_of_complex_lem_899 _ (c.bij.1 v h).1, aux_sym_7098]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => aux_eq_lem_11073 (congrFun q)).symm
  have h_step_11656 : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.aux_sym_4136 (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.aux_sym_7014 i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.aux_sym_7014 i), σ, ws, AuxStruct23.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.aux_sym_8744 f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.aux_lem_5776 (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_step_11656 ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨aux_sym_3389, fun a j f d =>
    ⟨(h_step_11656 ⟨_, r a f⟩).symm.subst (motive := aux_sym_10576 _) (hm a j f d), fun y => (congrFun (h_step_11656 _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (aux_sym_5928 (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((aux_sym_8675 j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (aux_sym_7098 _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end aux_sym_6671.aux_sym_3000.AuxNs1142
