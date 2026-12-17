import Proofs.Matrix.MatrixComplexAnalyticNeZero
import Proofs.Matrix.MatrixComplexAnalyticNeZero2
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.AuxNs3681
open AuxNs2828 (aux_sym_4052 aux_sym_5674 aux_sym_5121 aux_sym_3555 aux_sym_8154 W aux_sym_6979)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : aux_sym_5046 N} {y : E n}

def aux_sym_10665 (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem of_complex_analytic_lem_15 (a₀ : aux_sym_10665 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (aux_sym_8154 g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (aux_sym_5121 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((aux_sym_5121 c c).inv (aux_sym_4052 a₀.2))
theorem aux_sym_6589 (a : aux_sym_10665 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, aux_sym_3103 p' (τ y) j * fderiv ℝ τ y v j = ∑ j, aux_sym_3103 p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((aux_sym_3555 a').comp y (aux_sym_3555 t)).unique (((aux_sym_3555 u).smul (aux_sym_3555 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := aux_sym_4052 a.2
  have := star_ne_zero.2 s0
  rw [aux_sym_6979 a', aux_sym_6979 a.1, k, w, show ∀ x b c : E N, aux_sym_6129 x (b + c) = aux_sym_6129 x b + aux_sym_6129 x c from fun _ _ _ => dotProduct_add _ _ _, aux_sym_5674, aux_sym_5674, aux_sym_5674]
  field_simp
theorem deriv_eq_of_complex_analytic_lem_4 {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : aux_sym_10665 p₀ y) (a : aux_sym_10665 p y₂) (h_step_29319 : aux_sym_10665 p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : aux_sym_8154 g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
  have aux_sym_3724 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * aux_sym_8154 g p₀' p' φ' (τ₀ z) = s (φ z) * aux_sym_8154 g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [aux_sym_8154, aux_sym_8154, b, c.2, f.2, mulVec_smul, aux_sym_5674, aux_sym_5674, mul_inv]
    generalize (aux_sym_6129 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have aux_sym_5336 : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((aux_sym_3724 d').comp y (aux_sym_3555 t₀)).unique (((aux_sym_3555 t).comp y (aux_sym_3724 d)).congr_of_eventuallyEq e)) v
  have aux_sym_5555 : s₀ y * fderiv ℝ (aux_sym_8154 g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + aux_sym_8154 g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (aux_sym_8154 g p₀ p φ) y v + aux_sym_8154 g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((aux_sym_3555 u₀).mul ((aux_sym_3724 (of_complex_analytic_lem_15 h_step_29319 a' d')).comp y (aux_sym_3555 t₀))).unique
      ((((aux_sym_3555 u).comp y (aux_sym_3724 d)).mul (aux_sym_3724 (of_complex_analytic_lem_15 a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have aux_sym_3657 := aux_sym_6589 a₀ h_step_29319.1 t₀ u₀ e₀ v
  have aux_sym_9236 := aux_sym_6589 a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have aux_sym_4183 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have aux_sym_7150 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq aux_sym_5555))
  simp only [W, aux_sym_9322, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [aux_sym_5336, w, aux_sym_3657, aux_sym_9236, aux_sym_7150, aux_sym_4183]
  field_simp
  ring

variable {Z₀ Z : AuxNs6851 n} {e₀ : Z₀.M → aux_sym_5046 N} {e : Z.M → aux_sym_5046 N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : AuxStruct121 n Z₀.M} {c d : AuxStruct121 n Z.M} {x : Z₀.M}
theorem aux_sym_5223 (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : AuxStruct107) (cl : complexDef_582) (aux_sym_3724 : auxDef_11905 Φ) (q₀ : complexAnalyticEventuallyDef e₀ c₀ p₀ x) (q : complexAnalyticEventuallyDef e c p (Φ x))
include o aux_sym_3724 q₀ q
theorem aux_sym_10448 : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (aux_decl_16 Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.aux_sym_918 n Z₀ Z Φ).1 aux_sym_3724).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem aux_sym_267 : ContDiffAt ℝ ∞ (aux_sym_8154 g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  of_complex_analytic_lem_15 (AuxNs4015.val q₀).1 (by rw [aux_sym_5223 q₀.2.1]; exact (AuxNs4015.val q).1.1) (aux_sym_10448 o aux_sym_3724 q₀ q)
include cl
theorem aux_sym_7737 (r : aux_sym_8154 g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : complexAnalyticEventuallyDef e₀ d₀ p₀' x) (l : complexAnalyticEventuallyDef e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L aux_sym_79 c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := AuxNs4015.aux_sym_105 o cl q₀ l₀
  obtain ⟨s, u, f⟩ := AuxNs4015.aux_sym_105 o cl q l
  refine deriv_eq_of_complex_analytic_lem_4 (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (aux_sym_5223 q₀.2.1) (aux_sym_5223 l₀.2.1) (AuxNs4015.val q₀).1 (AuxNs4015.val q).1 (AuxNs4015.val l₀).1
    (AuxNs4015.val l).1.1 (AuxNs4015.aux_sym_5420 o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (AuxNs4015.aux_sym_5420 o q.1 l.1 q.2.1 l.2.1) u₀ u (aux_sym_10448 o aux_sym_3724 q₀ q) (aux_sym_10448 o aux_sym_3724 l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (AuxNs4015.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (AuxNs4015.ev q))] with z v w
  exact (aux_sym_5223 v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end aux_sym_7646.aux_sym_8701.AuxNs3681

namespace aux_sym_7646.aux_sym_8701
open AuxNs3681 in
open AuxNs2828 (aux_sym_4052 aux_sym_8154 W) in
theorem aux_lem_32788 : AuxStruct107 → complexDef_582 → traceDef_7 := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i aux_sym_3724 h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.aux_sym_5811 x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.aux_sym_5811 (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have aux_sym_6612 : aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [aux_sym_8154, aux_sym_5223 m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (AuxNs4015.val q₀).1.2).2.2 _ (AuxNs4015.val q).1.2).2.1 ?_) (inv_ne_zero (aux_sym_4052 (AuxNs4015.val q₀).1.2))
    rw [(AuxNs4015.val q₀).2, (AuxNs4015.val q).2]
    exact h x
  generalize hr : aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at aux_sym_6612
  refine ⟨aux_sym_3103 p₀, aux_sym_3103 p, fun y => -Complex.log (aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((aux_sym_267 (g := 1) o aux_sym_3724 q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ aux_sym_6612]
    exact Complex.one_mem_slitPlane
  filter_upwards [AuxNs4015.ev q₀, Φ.continuous.continuousAt.eventually (AuxNs4015.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have aux_sym_1371 := aux_sym_267 (g := 1) o aux_sym_3724 a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (aux_sym_1371.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => aux_sym_8154 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((aux_sym_1371.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero aux_sym_6612)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (aux_sym_7737 o cl aux_sym_3724 a b r1 (Q₀ z) (Q z))
  unfold complexDef_633
  rw [AuxNs459.aux_eq_lem_3698 a.2.1, c₀.left_inv a.2.1]
end aux_sym_7646.aux_sym_8701
