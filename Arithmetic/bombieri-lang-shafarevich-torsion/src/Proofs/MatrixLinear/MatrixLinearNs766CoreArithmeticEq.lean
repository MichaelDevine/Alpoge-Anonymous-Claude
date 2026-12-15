import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs766
variable {n N : ℕ}
theorem core_arithmetic_eq_lem_10506 (x u v : E N) : tensorLiouvilleDef_126 x (u + v) = tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 x v := dotProduct_add _ _ _
theorem convex_measure_le_lem_1476 (x : E N) (a : ℂ) (u : E N) : tensorLiouvilleDef_126 x (a • u) = a * tensorLiouvilleDef_126 x u := dotProduct_smul _ _ _
theorem matrix_linear_eq_lem_1804 (x y : E N) : star (tensorLiouvilleDef_126 x y) = tensorLiouvilleDef_126 y x := by simp [tensorLiouvilleDef_126, dotProduct, mul_comm]
theorem matrix_linear_eq_lem_816 (x u v : E N) : tensorLiouvilleDef_126 (u + v) x = tensorLiouvilleDef_126 u x + tensorLiouvilleDef_126 v x := by rw [← matrix_linear_eq_lem_1804, core_arithmetic_eq_lem_10506, star_add, matrix_linear_eq_lem_1804, matrix_linear_eq_lem_1804]
theorem matrix_linear_ne_zero_lem_356 (x : E N) (a : ℂ) (u : E N) : tensorLiouvilleDef_126 (a • u) x = star a * tensorLiouvilleDef_126 u x := by rw [← matrix_linear_eq_lem_1804, convex_measure_le_lem_1476, star_mul', matrix_linear_eq_lem_1804]
theorem matrix_linear_lt_lem_110 {x : E N} (h : x ≠ 0) : 0 < tensorLiouvilleDef_126 x x := dotProduct_star_self_pos_iff.2 h
def ArtinGaloisNs1316 (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := tensorLiouvilleDef_126 u' u / tensorLiouvilleDef_126 x₀ x - tensorLiouvilleDef_126 x₀ u * tensorLiouvilleDef_126 u' x / tensorLiouvilleDef_126 x₀ x ^ 2
  map_add' u v := by rw [core_arithmetic_eq_lem_10506, core_arithmetic_eq_lem_10506]; ring
  map_smul' a u := by rw [convex_measure_le_lem_1476, convex_measure_le_lem_1476, RingHom.id_apply, smul_eq_mul]; ring
theorem sum_eq_zero_lem_52 {x₀ x : E N} (h : tensorLiouvilleDef_126 x₀ x ≠ 0) (u' : E N) : ArtinGaloisNs1316 x₀ x u' x = 0 := by
  show tensorLiouvilleDef_126 u' x / tensorLiouvilleDef_126 x₀ x - tensorLiouvilleDef_126 x₀ x * tensorLiouvilleDef_126 u' x / tensorLiouvilleDef_126 x₀ x ^ 2 = 0
  field_simp
  ring
theorem sum_ne_zero_lem_42 (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : ArtinGaloisNs1316 x₀ x u' (D w) = ∑ j, w j * ArtinGaloisNs1316 x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem sum_eq_lem_712 {x₀ x : E N} (h : tensorLiouvilleDef_126 x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    ArtinGaloisNs1316 x₀ x u' (a • x + D w) = ∑ j, w j * ArtinGaloisNs1316 x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, sum_eq_zero_lem_52 h, smul_zero, zero_add, sum_ne_zero_lem_42]
theorem sum_eq_lem_1486 (x u u' : E N) : star (tensorLiouvilleDef_162 x u u') = tensorLiouvilleDef_162 x u' u := by
  simp only [tensorLiouvilleDef_162, star_sub, star_div₀, star_mul', star_pow, matrix_linear_eq_lem_1804]
  ring
theorem deriv_sum_eq_lem_14 (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : tensorLiouvilleDef_162 x v (D u) = ∑ l, tensorLiouvilleDef_162 x v (D (Pi.single l 1)) * star (u l) := by
  rw [← sum_eq_lem_1486, show tensorLiouvilleDef_162 x (D u) v = _ from sum_ne_zero_lem_42 x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (sum_eq_lem_1486 x _ v))
theorem sum_eq_lem_20 (p : E n → E N) (y w u : E n) : tensorLiouvilleDef_162 (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ norm_ne_zero_of_deriv_inj_lem p y *ᵥ star u :=
  (sum_ne_zero_lem_42 _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (deriv_sum_eq_lem_14 (p y) _ _ u))
theorem core_arithmetic_eq_lem_90 {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : tensorLiouvilleDef_162 (s • x) (s • u + a • x) (s • u' + b • x) = tensorLiouvilleDef_162 x u u' := by
  have r := (matrix_linear_lt_lem_110 x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [tensorLiouvilleDef_162, core_arithmetic_eq_lem_10506, matrix_linear_eq_lem_816, convex_measure_le_lem_1476, matrix_linear_ne_zero_lem_356]
  generalize star s = s' at t
  field_simp
  ring
theorem nat_deg_exists_lem_2 {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < tensorLiouvilleDef_162 x u u := by
  have r := matrix_linear_lt_lem_110 x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, tensorLiouvilleDef_126 x (u + a • x) = 0 := ⟨-(tensorLiouvilleDef_126 x u / tensorLiouvilleDef_126 x x), by rw [core_arithmetic_eq_lem_10506, convex_measure_le_lem_1476, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := core_arithmetic_eq_lem_90 one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, tensorLiouvilleDef_162, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (matrix_linear_lt_lem_110 ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem polynomial_rings_eq_lem_7108 {M : CoreArithmeticNs1920 n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → CoreArithmeticNs1920 n}
theorem det_ne_zero_lem_122 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem matrix_linear_eq_of_det_lem_88 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_ne_zero_lem_122 h).inv d).mul (det_ne_zero_lem_122 fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem matrix_linear_eq_lem_3780 {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => tensorLiouvilleDef_126 (a z) (b z)) y) (r : tensorLiouvilleDef_126 (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => ArtinGaloisNs1316 (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => ArtinGaloisNs1316 (x₀ z) (x z) (u' z) (u z)) = fun z => tensorLiouvilleDef_126 (u' z) (u z) * (tensorLiouvilleDef_126 (x₀ z) (x z))⁻¹ - tensorLiouvilleDef_126 (x₀ z) (u z) * tensorLiouvilleDef_126 (u' z) (x z) * (tensorLiouvilleDef_126 (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem matrix_linear_eq_lem_10260 (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => tensorLiouvilleDef_126 (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem matrix_linear_eq_lem_8460 (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => tensorLiouvilleDef_126 x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem matrix_linear_eq_lem_5168 (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem cont_deriv_ne_zero_lem (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (derivDef p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem matrix_linear_eq_lem_13918 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => tensorLiouvilleDef_162 (p z) (f z) (derivDef p z l)) y := by
  have a := matrix_linear_eq_lem_5168 hp
  have b := matrix_linear_eq_lem_5168 (cont_deriv_ne_zero_lem hp l)
  refine matrix_linear_eq_lem_3780 (x₀ := p) (x := p) (u := f) (u' := (derivDef p · l)) ?_ (matrix_linear_lt_lem_110 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨matrix_linear_eq_lem_10260 a a, matrix_linear_eq_lem_10260 a hf⟩, matrix_linear_eq_lem_10260 b a, matrix_linear_eq_lem_10260 b hf⟩
theorem matrix_linear_eq_lem_4002 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => ArtinGaloisNs1316 (p y) (p z) u' (f z)) y := by
  refine matrix_linear_eq_lem_3780 (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (matrix_linear_lt_lem_110 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨matrix_linear_eq_lem_8460 _ hp, matrix_linear_eq_lem_8460 _ hf⟩, matrix_linear_eq_lem_8460 _ hp, matrix_linear_eq_lem_8460 _ hf⟩
theorem deriv_eq_lem_424 (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => tensorLiouvilleDef_126 (f z) (g z)) L y ∧
    ∀ v, L v = tensorLiouvilleDef_126 (fderiv ℂ f y v) (g y) + tensorLiouvilleDef_126 (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, tensorLiouvilleDef_126, tensorLiouvilleDef_126, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem matrix_linear_eq_lem_7394 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    polynomialRingsDef_2 l (fun z => tensorLiouvilleDef_126 (p z) (g z) / tensorLiouvilleDef_126 (p z) (p z)) y = tensorLiouvilleDef_162 (p y) (g y) (derivDef p y l) ∧
    core_arithmetic_eq_zero_lem_70 l (fun z => tensorLiouvilleDef_126 (p z) (g z) / tensorLiouvilleDef_126 (p z) (p z)) y = tensorLiouvilleDef_126 (p y) (derivDef g y l) / tensorLiouvilleDef_126 (p y) (p y) - tensorLiouvilleDef_126 (p y) (g y) * tensorLiouvilleDef_126 (p y) (derivDef p y l) / tensorLiouvilleDef_126 (p y) (p y) ^ 2 := by
  have r := (matrix_linear_lt_lem_110 p0).ne'
  obtain ⟨A, hA, eA⟩ := deriv_eq_lem_424 hp hg
  obtain ⟨R, hR, coreArithmeticDef_1016⟩ := deriv_eq_lem_424 hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => tensorLiouvilleDef_126 (p z) (g z) / tensorLiouvilleDef_126 (p z) (p z)) y v = tensorLiouvilleDef_126 (p y) (g y) * (-(tensorLiouvilleDef_126 (p y) (p y) ^ 2)⁻¹ * R v) + (tensorLiouvilleDef_126 (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, coreArithmeticDef_1016] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, matrix_linear_ne_zero_lem_356, matrix_linear_ne_zero_lem_356, convex_measure_le_lem_1476, convex_measure_le_lem_1476, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [tensorLiouvilleDef_162, derivDef]
    linear_combination (tensorLiouvilleDef_126 (p y) (g y) * (tensorLiouvilleDef_126 (p y) (p y) ^ 2)⁻¹ * (tensorLiouvilleDef_126 (fderiv ℂ p y (Pi.single l 1)) (p y) - tensorLiouvilleDef_126 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (tensorLiouvilleDef_126 (p y) (p y))⁻¹ * (tensorLiouvilleDef_126 (p y) (fderiv ℂ g y (Pi.single l 1)) - tensorLiouvilleDef_126 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [derivDef]
    linear_combination -(tensorLiouvilleDef_126 (p y) (g y) * (tensorLiouvilleDef_126 (p y) (p y) ^ 2)⁻¹ * (tensorLiouvilleDef_126 (fderiv ℂ p y (Pi.single l 1)) (p y) - tensorLiouvilleDef_126 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (tensorLiouvilleDef_126 (p y) (p y))⁻¹ * (tensorLiouvilleDef_126 (p y) (fderiv ℂ g y (Pi.single l 1)) - tensorLiouvilleDef_126 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem mvpoly_poly_det_exists_lem_2 (hp : AnalyticAt ℂ p y) (j k : Fin n) : derivDef (derivDef p · j) y k = derivDef (derivDef p · k) y j := by
  have e : ∀ j k : Fin n, derivDef (derivDef p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : IsDerivEqZeroPred8 p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem matrix_eq_lem_36 : (norm_ne_zero_of_deriv_inj_lem p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => sum_eq_lem_1486 _ _ _, fun w polynomial_rings_lt_lem_158 => ?_⟩
  have := nat_deg_exists_lem_2 (nz h) (u := fderiv ℂ p y (star w)) fun a z => polynomial_rings_lt_lem_158 (star_eq_zero.1 (h.2 a _ z).2)
  rwa [sum_eq_lem_20, star_star] at this
theorem matrix_det_sum_eq_lem : (norm_ne_zero_of_deriv_inj_lem p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (matrix_eq_lem_36 h).isUnit).ne_zero
theorem matrix_linear_eventually_lem_142 (i j : Fin n) : ContDiffAt ℝ ∞ (norm_ne_zero_of_deriv_inj_lem p · i j) y := matrix_linear_eq_lem_13918 h.1 (nz h) (matrix_linear_eq_lem_5168 (cont_deriv_ne_zero_lem h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, IsDerivEqZeroPred8 p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (det_ne_zero_lem_122 (matrix_linear_eventually_lem_142 h)).continuousAt.eventually_ne (matrix_det_sum_eq_lem h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* norm_ne_zero_of_deriv_inj_lem p z := funext fun l => (map_zero _).symm.trans ((congrArg (ArtinGaloisNs1316 (p z) (p z) (derivDef p z l)) e).symm.trans (sum_eq_lem_712 (matrix_linear_lt_lem_110 b).ne' _ _ t w))
  have polynomial_rings_lt_lem_158 : w = 0 := ((polynomial_rings_eq_lem_7108 c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [polynomial_rings_lt_lem_158, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, polynomial_rings_lt_lem_158⟩
theorem submoduleMvpolyPolyDef (Y : E n → E N) (w : E n) : tensorLiouvilleDef_46 p Y y = w ↔ ∀ u, tensorLiouvilleDef_162 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, tensorLiouvilleDef_162 (p y) (Y y - fderiv ℂ p y w) (derivDef p y l) = tensorLiouvilleDef_162 (p y) (Y y) (derivDef p y l) - (w ᵥ* norm_ne_zero_of_deriv_inj_lem p y) l := fun l =>
    (map_sub (ArtinGaloisNs1316 (p y) (p y) (derivDef p y l)) _ _).trans (congrArg (tensorLiouvilleDef_162 (p y) (Y y) (derivDef p y l) - ·) (sum_ne_zero_lem_42 _ _ _ _ w))
  refine (polynomial_rings_eq_lem_7108 (matrix_det_sum_eq_lem h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [deriv_sum_eq_lem_14]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem matrix_linear_eq_of_deriv_lem (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (tensorLiouvilleDef_46 p Y) y := by
  let M : E n → CoreArithmeticNs1920 n := fun z => Matrix.of fun j l => ArtinGaloisNs1316 (p y) (p z) (derivDef p y l) (derivDef p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => matrix_linear_eq_lem_4002 h.1 (nz h) (cont_deriv_ne_zero_lem h.1 i) _
  have d : (M y).det ≠ 0 := matrix_det_sum_eq_lem h
  have a : ContDiffAt ℂ ω (fun z => (fun l => ArtinGaloisNs1316 (p y) (p z) (derivDef p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (matrix_linear_eq_of_det_lem_88 hM d (b := fun z l => ArtinGaloisNs1316 (p y) (p z) (derivDef p y l) (Y z)) fun l => matrix_linear_eq_lem_4002 h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (det_ne_zero_lem_122 hM).continuousAt.eventually_ne d, (matrix_linear_eq_lem_8460 (p y) h.1).continuousAt.eventually_ne (matrix_linear_lt_lem_110 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((polynomial_rings_eq_lem_7108 d _ u).2 (funext fun l => ?_)).trans ((polynomial_rings_eq_lem_7108 (matrix_det_sum_eq_lem i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact sum_eq_lem_712 r _ _ c u
  · rw [e]
    exact sum_eq_lem_712 (matrix_linear_lt_lem_110 (nz i)).ne' _ _ c u
theorem mvpoly_poly_eq_lem_4 (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : IsDerivEqZeroPred8 p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : norm_ne_zero_of_deriv_inj_lem p y = pull (fderiv ℝ τ y) (norm_ne_zero_of_deriv_inj_lem p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → tensorLiouvilleDef_46 p' Y' (τ y) = fderiv ℝ τ y (tensorLiouvilleDef_46 p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun zmodDef_270 => (submoduleMvpolyPolyDef h' Y' (fderiv ℂ τ y (tensorLiouvilleDef_46 p Y y))).2 fun u => ?_⟩
  · have := sum_eq_lem_20 p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, core_arithmetic_eq_lem_90 s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, zmodDef_270, add_sub_add_comm, ← smul_sub, ← sub_smul, core_arithmetic_eq_lem_90 s0 (nz h)]
    exact (submoduleMvpolyPolyDef h Y _).1 rfl u
end ProjectiveVarieties.CoreArithmeticNs3214.MatrixLinearNs766

namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs766
theorem matrix_linear_eq_lem_11742 : IsDerivSumIffPred2 := by
  intro n N p Y y h
  refine ⟨MatrixLinearNs766.ev h, matrix_eq_lem_36 h, (MatrixLinearNs766.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(matrix_linear_eq_lem_7394 i.1 (nz i) (cont_deriv_ne_zero_lem i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (sum_eq_lem_20 p y w w).symm, submoduleMvpolyPolyDef h Y,
    fun hY => contDiffAt_pi.2 (matrix_linear_eq_of_det_lem_88 (matrix_linear_eventually_lem_142 h) (matrix_det_sum_eq_lem h) (b := fun z l => tensorLiouvilleDef_162 (p z) (Y z) (derivDef p z l)) (matrix_linear_eq_lem_13918 h.1 (nz h) hY)),
    fun hY => ⟨fun l => (matrix_linear_eq_lem_7394 h.1 (nz h) hY l).1.trans (congrFun ((polynomial_rings_eq_lem_7108 (matrix_det_sum_eq_lem h) _ _).1 (rfl : tensorLiouvilleDef_46 p Y y = _)) l), matrix_linear_eq_of_deriv_lem h hY⟩, MatrixLinearNs766.mvpoly_poly_eq_lem_4 h⟩
  · simp only [tensorLiouvilleDef_76, div_eq_mul_inv]
    exact (matrix_linear_eq_lem_10260 (matrix_linear_eq_lem_5168 i.1) (matrix_linear_eq_lem_5168 (cont_deriv_ne_zero_lem i.1 j))).mul ((matrix_linear_eq_lem_10260 (matrix_linear_eq_lem_5168 i.1) (matrix_linear_eq_lem_5168 i.1)).inv (matrix_linear_lt_lem_110 (nz i)).ne')
  · refine (matrix_linear_eq_lem_7394 i.1 (nz i) (cont_deriv_ne_zero_lem i.1 j) k).2.trans (Eq.trans ?_ (matrix_linear_eq_lem_7394 i.1 (nz i) (cont_deriv_ne_zero_lem i.1 k) j).2.symm)
    rw [mvpoly_poly_det_exists_lem_2 i.1 j k, mul_comm]
end ProjectiveVarieties.CoreArithmeticNs3214
