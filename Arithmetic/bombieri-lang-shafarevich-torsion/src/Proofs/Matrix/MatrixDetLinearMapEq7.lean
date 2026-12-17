import Proofs.MvPolynomial.MvpolyMatrixDet30

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701.aux_sym_2679
variable {n N : ℕ}
theorem aux_eq_lem_6757 (x u v : E N) : aux_sym_6129 x (u + v) = aux_sym_6129 x u + aux_sym_6129 x v := dotProduct_add _ _ _
theorem aux_sym_3973 (x : E N) (a : ℂ) (u : E N) : aux_sym_6129 x (a • u) = a * aux_sym_6129 x u := dotProduct_smul _ _ _
theorem aux_eq_lem_2288 (x y : E N) : star (aux_sym_6129 x y) = aux_sym_6129 y x := by simp [aux_sym_6129, dotProduct, mul_comm]
theorem aux_eq_lem_1019 (x u v : E N) : aux_sym_6129 (u + v) x = aux_sym_6129 u x + aux_sym_6129 v x := by rw [← aux_eq_lem_2288, aux_eq_lem_6757, star_add, aux_eq_lem_2288, aux_eq_lem_2288]
theorem eq_of_complex_lem_429 (x : E N) (a : ℂ) (u : E N) : aux_sym_6129 (a • u) x = star a * aux_sym_6129 u x := by rw [← aux_eq_lem_2288, aux_sym_3973, star_mul', aux_eq_lem_2288]
theorem aux_lt_lem_302 {x : E N} (h : x ≠ 0) : 0 < aux_sym_6129 x x := dotProduct_star_self_pos_iff.2 h
def AuxStruct153 (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := aux_sym_6129 u' u / aux_sym_6129 x₀ x - aux_sym_6129 x₀ u * aux_sym_6129 u' x / aux_sym_6129 x₀ x ^ 2
  map_add' u v := by rw [aux_eq_lem_6757, aux_eq_lem_6757]; ring
  map_smul' a u := by rw [aux_sym_3973, aux_sym_3973, RingHom.id_apply, smul_eq_mul]; ring
theorem aux_eq_zero_lem_470 {x₀ x : E N} (h : aux_sym_6129 x₀ x ≠ 0) (u' : E N) : AuxStruct153 x₀ x u' x = 0 := by
  show aux_sym_6129 u' x / aux_sym_6129 x₀ x - aux_sym_6129 x₀ x * aux_sym_6129 u' x / aux_sym_6129 x₀ x ^ 2 = 0
  field_simp
  ring
theorem sum_eq_of_complex_lem_31 (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : AuxStruct153 x₀ x u' (D w) = ∑ j, w j * AuxStruct153 x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem sum_eq_of_complex_lem_23 {x₀ x : E N} (h : aux_sym_6129 x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    AuxStruct153 x₀ x u' (a • x + D w) = ∑ j, w j * AuxStruct153 x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, aux_eq_zero_lem_470 h, smul_zero, zero_add, sum_eq_of_complex_lem_31]
theorem aux_eq_lem_9275 (x u u' : E N) : star (complexDef_530 x u u') = complexDef_530 x u' u := by
  simp only [complexDef_530, star_sub, star_div₀, star_mul', star_pow, aux_eq_lem_2288]
  ring
theorem sum_eq_of_complex_lem_15 (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : complexDef_530 x v (D u) = ∑ l, complexDef_530 x v (D (Pi.single l 1)) * star (u l) := by
  rw [← aux_eq_lem_9275, show complexDef_530 x (D u) v = _ from sum_eq_of_complex_lem_31 x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (aux_eq_lem_9275 x _ v))
theorem aux_sym_110 (p : E n → E N) (y w u : E n) : complexDef_530 (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ aux_sym_98 p y *ᵥ star u :=
  (sum_eq_of_complex_lem_31 _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (sum_eq_of_complex_lem_15 (p y) _ _ u))
theorem aux_decl_130 {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : complexDef_530 (s • x) (s • u + a • x) (s • u' + b • x) = complexDef_530 x u u' := by
  have r := (aux_lt_lem_302 x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [complexDef_530, aux_eq_lem_6757, aux_eq_lem_1019, aux_sym_3973, eq_of_complex_lem_429]
  generalize star s = s' at t
  field_simp
  ring
theorem aux_sym_233 {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < complexDef_530 x u u := by
  have r := aux_lt_lem_302 x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, aux_sym_6129 x (u + a • x) = 0 := ⟨-(aux_sym_6129 x u / aux_sym_6129 x x), by rw [aux_eq_lem_6757, aux_sym_3973, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := aux_decl_130 one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, complexDef_530, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (aux_lt_lem_302 ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem aux_sym_10539 {M : aux_sym_5046 n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → aux_sym_5046 n}
theorem det_lem_42 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem of_det_lem_27 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_lem_42 h).inv d).mul (det_lem_42 fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem aux_lem_8956 {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => aux_sym_6129 (a z) (b z)) y) (r : aux_sym_6129 (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => AuxStruct153 (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => AuxStruct153 (x₀ z) (x z) (u' z) (u z)) = fun z => aux_sym_6129 (u' z) (u z) * (aux_sym_6129 (x₀ z) (x z))⁻¹ - aux_sym_6129 (x₀ z) (u z) * aux_sym_6129 (u' z) (x z) * (aux_sym_6129 (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem aux_lem_24233 (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => aux_sym_6129 (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem complex_of_analytic_lem_2 (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => aux_sym_6129 x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem of_complex_analytic_lem_6 (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem complex_analytic_lem_119 (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (aux_decl_36 p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem of_complex_analytic_lem_21 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => complexDef_530 (p z) (f z) (aux_decl_36 p z l)) y := by
  have a := of_complex_analytic_lem_6 hp
  have b := of_complex_analytic_lem_6 (complex_analytic_lem_119 hp l)
  refine aux_lem_8956 (x₀ := p) (x := p) (u := f) (u' := (aux_decl_36 p · l)) ?_ (aux_lt_lem_302 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨aux_lem_24233 a a, aux_lem_24233 a hf⟩, aux_lem_24233 b a, aux_lem_24233 b hf⟩
theorem complex_of_analytic_lem (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => AuxStruct153 (p y) (p z) u' (f z)) y := by
  refine aux_lem_8956 (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (aux_lt_lem_302 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨complex_of_analytic_lem_2 _ hp, complex_of_analytic_lem_2 _ hf⟩, complex_of_analytic_lem_2 _ hp, complex_of_analytic_lem_2 _ hf⟩
theorem complex_deriv_eq_of_analytic_lem_4 (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => aux_sym_6129 (f z) (g z)) L y ∧
    ∀ v, L v = aux_sym_6129 (fderiv ℂ f y v) (g y) + aux_sym_6129 (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, aux_sym_6129, aux_sym_6129, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem eq_of_complex_analytic_lem_7 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    aux_decl_11 l (fun z => aux_sym_6129 (p z) (g z) / aux_sym_6129 (p z) (p z)) y = complexDef_530 (p y) (g y) (aux_decl_36 p y l) ∧
    aux_sym_874 l (fun z => aux_sym_6129 (p z) (g z) / aux_sym_6129 (p z) (p z)) y = aux_sym_6129 (p y) (aux_decl_36 g y l) / aux_sym_6129 (p y) (p y) - aux_sym_6129 (p y) (g y) * aux_sym_6129 (p y) (aux_decl_36 p y l) / aux_sym_6129 (p y) (p y) ^ 2 := by
  have r := (aux_lt_lem_302 p0).ne'
  obtain ⟨A, hA, eA⟩ := complex_deriv_eq_of_analytic_lem_4 hp hg
  obtain ⟨R, hR, aux_sym_3783⟩ := complex_deriv_eq_of_analytic_lem_4 hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => aux_sym_6129 (p z) (g z) / aux_sym_6129 (p z) (p z)) y v = aux_sym_6129 (p y) (g y) * (-(aux_sym_6129 (p y) (p y) ^ 2)⁻¹ * R v) + (aux_sym_6129 (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, aux_sym_3783] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, eq_of_complex_lem_429, eq_of_complex_lem_429, aux_sym_3973, aux_sym_3973, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [complexDef_530, aux_decl_36]
    linear_combination (aux_sym_6129 (p y) (g y) * (aux_sym_6129 (p y) (p y) ^ 2)⁻¹ * (aux_sym_6129 (fderiv ℂ p y (Pi.single l 1)) (p y) - aux_sym_6129 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (aux_sym_6129 (p y) (p y))⁻¹ * (aux_sym_6129 (p y) (fderiv ℂ g y (Pi.single l 1)) - aux_sym_6129 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [aux_decl_36]
    linear_combination -(aux_sym_6129 (p y) (g y) * (aux_sym_6129 (p y) (p y) ^ 2)⁻¹ * (aux_sym_6129 (fderiv ℂ p y (Pi.single l 1)) (p y) - aux_sym_6129 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (aux_sym_6129 (p y) (p y))⁻¹ * (aux_sym_6129 (p y) (fderiv ℂ g y (Pi.single l 1)) - aux_sym_6129 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem aux_sym_4684 (hp : AnalyticAt ℂ p y) (j k : Fin n) : aux_decl_36 (aux_decl_36 p · j) y k = aux_decl_36 (aux_decl_36 p · k) y j := by
  have e : ∀ j k : Fin n, aux_decl_36 (aux_decl_36 p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : auxDef_8270 p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem aux_decl_266 : (aux_sym_98 p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => aux_eq_lem_9275 _ _ _, fun w aux_sym_6643 => ?_⟩
  have := aux_sym_233 (nz h) (u := fderiv ℂ p y (star w)) fun a z => aux_sym_6643 (star_eq_zero.1 (h.2 a _ z).2)
  rwa [aux_sym_110, star_star] at this
theorem aux_decl_179 : (aux_sym_98 p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (aux_decl_266 h).isUnit).ne_zero
theorem aux_lem_25539 (i j : Fin n) : ContDiffAt ℝ ∞ (aux_sym_98 p · i j) y := of_complex_analytic_lem_21 h.1 (nz h) (of_complex_analytic_lem_6 (complex_analytic_lem_119 h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, auxDef_8270 p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (det_lem_42 (aux_lem_25539 h)).continuousAt.eventually_ne (aux_decl_179 h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* aux_sym_98 p z := funext fun l => (map_zero _).symm.trans ((congrArg (AuxStruct153 (p z) (p z) (aux_decl_36 p z l)) e).symm.trans (sum_eq_of_complex_lem_23 (aux_lt_lem_302 b).ne' _ _ t w))
  have aux_sym_6643 : w = 0 := ((aux_sym_10539 c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [aux_sym_6643, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, aux_sym_6643⟩
theorem aux_decl_35 (Y : E n → E N) (w : E n) : aux_decl_538 p Y y = w ↔ ∀ u, complexDef_530 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, complexDef_530 (p y) (Y y - fderiv ℂ p y w) (aux_decl_36 p y l) = complexDef_530 (p y) (Y y) (aux_decl_36 p y l) - (w ᵥ* aux_sym_98 p y) l := fun l =>
    (map_sub (AuxStruct153 (p y) (p y) (aux_decl_36 p y l)) _ _).trans (congrArg (complexDef_530 (p y) (Y y) (aux_decl_36 p y l) - ·) (sum_eq_of_complex_lem_31 _ _ _ _ w))
  refine (aux_sym_10539 (aux_decl_179 h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [sum_eq_of_complex_lem_15]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem complex_analytic_of_deriv_lem_7 (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (aux_decl_538 p Y) y := by
  let M : E n → aux_sym_5046 n := fun z => Matrix.of fun j l => AuxStruct153 (p y) (p z) (aux_decl_36 p y l) (aux_decl_36 p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => complex_of_analytic_lem h.1 (nz h) (complex_analytic_lem_119 h.1 i) _
  have d : (M y).det ≠ 0 := aux_decl_179 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => AuxStruct153 (p y) (p z) (aux_decl_36 p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (of_det_lem_27 hM d (b := fun z l => AuxStruct153 (p y) (p z) (aux_decl_36 p y l) (Y z)) fun l => complex_of_analytic_lem h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (det_lem_42 hM).continuousAt.eventually_ne d, (complex_of_analytic_lem_2 (p y) h.1).continuousAt.eventually_ne (aux_lt_lem_302 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((aux_sym_10539 d _ u).2 (funext fun l => ?_)).trans ((aux_sym_10539 (aux_decl_179 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact sum_eq_of_complex_lem_23 r _ _ c u
  · rw [e]
    exact sum_eq_of_complex_lem_23 (aux_lt_lem_302 (nz i)).ne' _ _ c u
theorem aux_sym_79 (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : auxDef_8270 p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : aux_sym_98 p y = pull (fderiv ℝ τ y) (aux_sym_98 p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → aux_decl_538 p' Y' (τ y) = fderiv ℝ τ y (aux_decl_538 p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun aux_sym_7699 => (aux_decl_35 h' Y' (fderiv ℂ τ y (aux_decl_538 p Y y))).2 fun u => ?_⟩
  · have := aux_sym_110 p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, aux_decl_130 s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, aux_sym_7699, add_sub_add_comm, ← smul_sub, ← sub_smul, aux_decl_130 s0 (nz h)]
    exact (aux_decl_35 h Y _).1 rfl u
end aux_sym_7646.aux_sym_8701.aux_sym_2679

namespace aux_sym_7646.aux_sym_8701
open aux_sym_2679
theorem aux_lem_27861 : complexAnalyticDerivDef_6 := by
  intro n N p Y y h
  refine ⟨aux_sym_2679.ev h, aux_decl_266 h, (aux_sym_2679.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(eq_of_complex_analytic_lem_7 i.1 (nz i) (complex_analytic_lem_119 i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (aux_sym_110 p y w w).symm, aux_decl_35 h Y,
    fun hY => contDiffAt_pi.2 (of_det_lem_27 (aux_lem_25539 h) (aux_decl_179 h) (b := fun z l => complexDef_530 (p z) (Y z) (aux_decl_36 p z l)) (of_complex_analytic_lem_21 h.1 (nz h) hY)),
    fun hY => ⟨fun l => (eq_of_complex_analytic_lem_7 h.1 (nz h) hY l).1.trans (congrFun ((aux_sym_10539 (aux_decl_179 h) _ _).1 (rfl : aux_decl_538 p Y y = _)) l), complex_analytic_of_deriv_lem_7 h hY⟩, aux_sym_2679.aux_sym_79 h⟩
  · simp only [aux_sym_3103, div_eq_mul_inv]
    exact (aux_lem_24233 (of_complex_analytic_lem_6 i.1) (of_complex_analytic_lem_6 (complex_analytic_lem_119 i.1 j))).mul ((aux_lem_24233 (of_complex_analytic_lem_6 i.1) (of_complex_analytic_lem_6 i.1)).inv (aux_lt_lem_302 (nz i)).ne')
  · refine (eq_of_complex_analytic_lem_7 i.1 (nz i) (complex_analytic_lem_119 i.1 j) k).2.trans (Eq.trans ?_ (eq_of_complex_analytic_lem_7 i.1 (nz i) (complex_analytic_lem_119 i.1 k) j).2.symm)
    rw [aux_sym_4684 i.1 j k, mul_comm]
end aux_sym_7646.aux_sym_8701
