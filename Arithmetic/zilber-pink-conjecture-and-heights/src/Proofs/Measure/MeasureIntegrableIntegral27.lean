import Proofs.Matrix.MatrixSubmoduleLinearMapEq3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev aux_sym_8062 (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def aux_sym_297 (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem aux_lem_25361 : IsOpenQuotientMap (aux_sym_297 (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def aux_sym_4565 (x : UnitAddTorus d) : d → ℝ := Function.surjInv aux_lem_25361.surjective x
theorem aux_eq_lem_15518 (t : d → ℝ) : ∃ m : d → ℤ, aux_decl_24 (aux_sym_4565 (aux_sym_297 t)) = aux_decl_24 t + aux_sym_7755 m := by
  have h : aux_sym_297 (aux_sym_4565 (aux_sym_297 t)) = aux_sym_297 t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, aux_sym_4565 (aux_sym_297 t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [aux_decl_24, hm, aux_eq_lem_4516]⟩
theorem aux_eq_lem_4455 (n : d → ℤ) (t : d → ℝ) : mFourier n (aux_sym_297 t) = ex (aux_sym_7755 n ⬝ᵥ aux_decl_24 t) := by
  simp only [mFourier, aux_sym_297, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [aux_eq_lem_4516, aux_decl_24, mul_assoc]

def AuxStruct325 (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + aux_sym_7755 m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + aux_decl_24 (aux_sym_4565 x))
def aux_decl_264 (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂aux_sym_8062 d
variable {G : (d → ℂ) → ℂ}
theorem eq_of_complex_lem_938 (hp : AuxStruct325 G) (w : d → ℂ) (t : d → ℝ) : hat G w (aux_sym_297 t) = G (w + aux_decl_24 t) := by
  obtain ⟨m, hm⟩ := aux_eq_lem_15518 t
  rw [hat, hm, ← add_assoc, hp]
theorem complex_continuous_lem_26 (hc : Continuous G) (hp : AuxStruct325 G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap aux_lem_25361).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, eq_of_complex_lem_938 hp]
  unfold aux_decl_24; fun_prop
theorem integrable_of_complex_continuous_lem_8 (hc : Continuous G) (hp : AuxStruct325 G) (w : d → ℂ) : Integrable (hat G w) (aux_sym_8062 d) :=
  ((complex_continuous_lem_26 hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem eq_of_complex_lem_469 (hp : AuxStruct325 G) {w : d → ℂ} (hw : aux_sym_5734 w) : aux_decl_264 G w = aux_decl_264 G 0 := by
  rw [aux_decl_264, aux_decl_264, ← integral_add_right_eq_self (hat G 0) (aux_sym_297 fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := aux_lem_25361.surjective x
  have : aux_sym_297 t + (aux_sym_297 fun i => (w i).re) = aux_sym_297 (t + fun i => (w i).re) := by ext i; simp [aux_sym_297]
  rw [this, eq_of_complex_lem_938 hp, eq_of_complex_lem_938 hp]; congr 1
  ext i; apply Complex.ext <;> simp [aux_decl_24, hw i, add_comm]
theorem complex_deriv_lem_132 (he : aux_sym_10343 G) (hp : AuxStruct325 G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => aux_decl_264 G (p + ζ • q) := by
  intro h_step_10285
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (complex_continuous_lem_26 he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + aux_decl_24 (aux_sym_4565 x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall h_step_10285 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := aux_sym_8062 d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds h_step_10285 one_pos)
    (Eventually.of_forall fun ζ => (integrable_of_complex_continuous_lem_8 he.1 hp _).1) (integrable_of_complex_continuous_lem_8 he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ h_step_10285
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem eq_of_complex_lem_449 (he : aux_sym_10343 G) (hp : AuxStruct325 G) (w : d → ℂ) : aux_decl_264 G w = aux_decl_264 G 0 := by
  have := aux_lem_1866 ((complex_deriv_lem_132 he hp (aux_decl_24 fun i => (w i).re) (aux_decl_24 fun i => (w i).im)).sub_const (aux_decl_264 G 0))
    (fun x => sub_eq_zero.2 (eq_of_complex_lem_469 hp fun i => by simp [aux_decl_24])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [aux_decl_24]
theorem eq_zero_of_complex_lem_73 (he : aux_sym_10343 G) (hp : AuxStruct325 G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (aux_sym_7755 n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : aux_decl_264 G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.aux_eq_zero_lem_1588 (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (complex_continuous_lem_26 he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂aux_sym_8062 d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂aux_sym_8062 d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := aux_lem_25361.surjective x
      rw [aux_eq_lem_4455, eq_of_complex_lem_938 hp, eq_of_complex_lem_938 hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * aux_decl_264 G w = 0
    rw [eq_of_complex_lem_449 he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (aux_sym_297 fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [eq_of_complex_lem_938 hp, zero_add, ← hy.eq] at this
theorem eq_of_complex_norm_lem_3 {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (aux_sym_7755 (n ξ) ⬝ᵥ aux_decl_24 t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := aux_lem_25361.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [aux_eq_lem_4455] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (aux_sym_8062 d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (aux_sym_8062 d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end aux_sym_9078.AuxNs6879
