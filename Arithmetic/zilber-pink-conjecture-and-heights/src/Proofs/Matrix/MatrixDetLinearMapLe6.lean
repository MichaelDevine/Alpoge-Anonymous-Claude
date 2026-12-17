import Proofs.Matrix.MatrixDetComplexEq40
import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.Integration.IntegralMatrixDetMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.P
open Matrix Complex Filter Topology Metric aux_sym_2281.B
open aux_sym_6671.aux_sym_298 (AuxStruct68 auxDef_11976)
variable {D : AuxStruct54} {f f' : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {γ δ : aux_sym_5527 D.n}

theorem aux_sym_95 (y : aux_sym_3583 D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem aux_sym_9876 (h : f ∈ D.aux_sym_4913) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.aux_sym_4913 :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem aux_lem_2751 (h : D.aux_sym_8435 f) (h' : D.aux_sym_8435 f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.aux_sym_8435 fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem of_complex_lem_818 {ι : Type} {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, D.aux_sym_8435 (F i)) (s : Finset ι) : D.aux_sym_8435 fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def aux_sym_10006 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ) where
  carrier := D.aux_sym_4913
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (aux_sym_95 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (aux_sym_95 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def aux_sym_10389 (F : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ aux_sym_10006 D
section
variable {F F' : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ}
theorem aux_sym_5526 {ι : Type} (s : Finset ι) {u : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, u i ∈ aux_sym_10006 D) : (fun y => ∑ i ∈ s, u i y) ∈ aux_sym_10006 D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem aux_sym_10389.const (A : aux_sym_5046 D.n ℂ) : aux_sym_10389 fun _ => A := fun i j => (aux_sym_10006 D).algebraMap_mem (A i j)
theorem aux_sym_10389.add (h : aux_sym_10389 F) (h' : aux_sym_10389 F') : aux_sym_10389 fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem aux_sym_10389.smul (h : aux_sym_10389 F) (c : ℂ) : aux_sym_10389 fun y => c • F y := fun i j => (aux_sym_10006 D).smul_mem (h i j) c
theorem aux_sym_10389.mul (h : aux_sym_10389 F) (h' : aux_sym_10389 F') : aux_sym_10389 fun y => F y * F' y := fun i j =>
  aux_sym_5526 Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem aux_sym_10389.det (h : aux_sym_10389 F) : (fun y => (F y).det) ∈ aux_sym_10006 D := by
  simp only [det_apply']
  exact aux_sym_5526 _ fun σ => mul_mem ((aux_sym_10006 D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem aux_sym_8271 (c : AuxStruct68 D) : D.aux_sym_8435 f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v aux_sym_6589 => by
      rw [← (c.bij.2 _ (c.bij.1 v aux_sym_6589).1).2.2, (c.bij.1 v aux_sym_6589).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v aux_sym_6589 => ⟨_, (c.bij.1 v aux_sym_6589).1, e v aux_sym_6589⟩).congr
      fun v aux_sym_6589 => (b _ (c.bij.1 v aux_sym_6589).1).trans (congrArg φ (e v aux_sym_6589))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem continuous_lem_21 (c : AuxStruct68 D) (h : D.aux_sym_8435 f) : ContinuousOn f D.X :=
  ((((aux_sym_8271 c).1 h).continuousOn.comp c.aux_sym_5420.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem aux_sym_3679 (c : AuxStruct68 D) {v : Fin c.N → ℂ} (aux_sym_6589 : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds aux_sym_6589)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.aux_sym_5420.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem of_complex_filter_lem (c : AuxStruct68 D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i, D.aux_sym_8435 (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.aux_sym_8435 f := (aux_sym_8271 c).2 fun v aux_sym_6589 => by
  obtain ⟨r, p, s, K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_3679 c aux_sym_6589
  have t := ((u K aux_sym_5336 aux_sym_5555).comp c.pt).mono aux_sym_3657
  have d := fun i => ((aux_sym_8271 c).1 (h i)).mono s
  exact (aux_sym_2281.IntegralMatrixNs.complex_analytic_of_deriv_lem_3 p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => aux_sym_2281.IntegralMatrixNs.aux_sym_2698 hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => aux_sym_2281.IntegralMatrixNs.aux_sym_215 (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem aux_sym_9938 (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem aux_sym_10662 (γ δ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (γ * δ) y = aux_sym_47 γ (aux_sym_47 δ y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_4990 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem aux_sym_324 (y : aux_sym_3583 D.n ℝ) : aux_sym_47 (1 : aux_sym_5527 D.n) y = y := (congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)
theorem aux_sym_1428 (γ δ : aux_sym_5527 D.n) : aux_sym_364 D (γ * δ) = aux_sym_364 D γ * aux_sym_364 D δ := aux_eq_lem_4990 γ δ
theorem aux_mem_lem_2071 (c : AuxStruct68 D) (h : auxDef_4889 D.L D.y₀ γ) (m : f ∈ D.aux_sym_4913) : (fun y => f (aux_sym_47 γ y)) ∈ D.aux_sym_4913 := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (aux_sym_6589 : v ∈ c.Ω) => c.bij.2 _ (aux_sym_9938 h (c.bij.1 v aux_sym_6589).1)
  obtain ⟨A, p, e⟩ := (aux_sym_7426 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(aux_sym_8271 c).2 ((((aux_sym_8271 c).1 a).comp (c.aux_sym_5811 γ h).differentiableOn fun v aux_sym_6589 => (mm v aux_sym_6589).1).congr
    fun v aux_sym_6589 => congrArg f (mm v aux_sym_6589).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (aux_sym_9938 h hy)).trans ?_⟩
  have : ‖aux_sym_47 γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : auxDef_10560)
include cn
theorem aux_sym_6829 : aux_sym_10389 (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : aux_sym_10389 fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact aux_sym_5526 _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((aux_sym_10006 D).algebraMap_mem _)
  have := ((aux_sym_10389.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem mem_of_complex_lem_2 (g : aux_sym_5046 D.n ℂ) : D.aux_sym_9256 g ∈ D.aux_sym_4913 :=
  ((((aux_sym_10389.const _).mul (aux_sym_6829 cn)).mul (aux_sym_10389.const _)).add (aux_sym_10389.const _)).det
theorem aux_sym_8275 (h : auxDef_4889 D.L D.y₀ γ) (hy : y ∈ D.X) : D.aux_sym_9256 (aux_sym_364 D γ) y ≠ 0 ∧
    (∀ g, D.aux_sym_9256 (g * aux_sym_364 D γ) y = D.aux_sym_9256 g (aux_sym_47 γ y) * D.aux_sym_9256 (aux_sym_364 D γ) y) ∧
      aux_decl_156 D (aux_sym_47 γ y) * ‖D.aux_sym_9256 (aux_sym_364 D γ) y‖ ^ 2 = aux_decl_156 D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (aux_eq_lem_10405 h).1 y hy _ ((aux_eq_lem_10405 h).2.2 y hy)
  rw [show (aux_sym_364 D γ).map star = aux_sym_364 D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (aux_eq_lem_10405 h).1.1] at c
  exact ⟨a, b, c⟩
theorem aux_eq_lem_13875 (hy : y ∈ D.X) : D.aux_sym_9256 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem aux_lem_1976 (aux_sym_1771 : auxDef_11976) (lv : F.aux_sym_3085) : subalgebraComplexDef_3 := fun D => by
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have m : ∀ γ k f, auxDef_4889 D.L D.y₀ γ → f ∈ D.aux_sym_4913 → aux_sym_120 D γ k f ∈ D.aux_sym_4913 := fun γ k f h m =>
    aux_sym_9876 (aux_mem_lem_2071 c h ((aux_sym_10006 D).mul_mem m ((aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn (aux_sym_364 D γ⁻¹)) k))) fun y hy => by
      have e := (aux_sym_8275 cn h hy).2.1 (aux_sym_364 D γ⁻¹)
      rw [show aux_sym_364 D γ⁻¹ * aux_sym_364 D γ = 1 from (aux_eq_lem_10532 γ).2, aux_eq_lem_13875 cn hy] at e
      rw [aux_sym_120, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨aux_sym_10006 D, fun _ => Iff.rfl⟩, mem_of_complex_lem_2 cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (aux_sym_9938 h hy))⟩⟩⟩
  · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ aux_sym_8407)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (aux_sym_6691 s r).mul_left _).mul_right _⟩) _ (aux_sym_9938 h hy)
    have e1 := (aux_sym_8275 cn h hy).2.1 (aux_sym_364 D (γ * δ * γ⁻¹))
    rw [← aux_sym_1428, inv_mul_cancel_right, aux_sym_1428, (aux_sym_8275 cn aux_sym_8407 hy).2.1] at e1
    rw [← aux_sym_10662, inv_mul_cancel_right, aux_sym_10662, ← aux_sym_364] at e
    rw [aux_sym_120, aux_sym_120, e, ← aux_sym_364, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (aux_sym_8275 cn h (aux_sym_9938 aux_sym_8407 hy)).1)
      (pow_ne_zero _ (aux_sym_8275 cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (aux_sym_8275 cn h hy).1
    rw [aux_sym_120, norm_div, norm_pow, ← (aux_sym_8275 cn h hy).2.2]
    field_simp
    ring

end aux_sym_6671.aux_sym_10665.P
