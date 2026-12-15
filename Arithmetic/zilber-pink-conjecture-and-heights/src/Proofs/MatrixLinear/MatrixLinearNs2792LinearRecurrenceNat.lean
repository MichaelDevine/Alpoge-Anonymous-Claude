import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs642.MatrixLinearNs2792
open Matrix Complex CoreArithmeticNs192 MatrixLinearNs642.B
open scoped ComplexOrder
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 IsAbsExistsPred6 absDef_314 artinGaloisDef_132 coefficientNorm matrixMatrixDef_250)
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 matrix_linear_nonempty_lem_12 matrix_linear_prop_of_mvpoly_poly_lem_2 matrixLinearDef_510 MatrixLinearNs718 IsFrame)

section
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def LinearRecurrenceNatNs8 (f : ι → X) : Prop := ∃ K, IsCompact K ∧ ∀ i, f i ∈ K
theorem LinearRecurrenceNatNs8.map {f : ι → X} (h : LinearRecurrenceNatNs8 f) {φ : X → Y} (c : Continuous φ) {f' : ι → Y} (e : ∀ i, f' i = φ (f i)) : LinearRecurrenceNatNs8 f' :=
  let ⟨_, a, b⟩ := h; ⟨_, a.image c, fun i => ⟨_, b i, (e i).symm⟩⟩
theorem LinearRecurrenceNatNs8.sum_prod_mem_of_mvpoly_poly_lem {f : ι → X} {f' : ι → Y} (h : LinearRecurrenceNatNs8 f) (h' : LinearRecurrenceNatNs8 f') : LinearRecurrenceNatNs8 fun i => (f i, f' i) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.prod a', fun i => ⟨b i, b' i⟩⟩
theorem LinearRecurrenceNatNs8.coreArithmeticDef_34 {α : Type} {f : ι → α → X} (h : ∀ a, LinearRecurrenceNatNs8 fun i => f i a) : LinearRecurrenceNatNs8 f := by
  choose K a b using h
  exact ⟨_, isCompact_univ_pi a, fun i p _ => b p i⟩
theorem LinearRecurrenceNatNs8.le {f : ι → ℝ} (h : LinearRecurrenceNatNs8 f) : ∃ C, ∀ i, f i ≤ C :=
  let ⟨_, a, b⟩ := h; let ⟨C, e⟩ := a.bddAbove; ⟨C, fun i => e (b i)⟩
theorem LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ι → E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : LinearRecurrenceNatNs8 f :=
  ⟨_, isCompact_closedBall 0 C, fun i => mem_closedBall_zero_iff.2 (h i)⟩
theorem LinearRecurrenceNatNs8.matrix_linear_prop_of_matrix_inj_lem_2 {κ : Type} [Fintype κ] {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (j : Function.Injective φ)
    {f : ι → Fin n → ℝ} (h : LinearRecurrenceNatNs8 fun i => φ (f i)) : LinearRecurrenceNatNs8 f := by
  obtain ⟨l, e⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  exact h.map l.continuous_of_finiteDimensional fun i => (LinearMap.congr_fun e (f i)).symm
end

theorem core_arithmetic_eq_lem_244 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {N M : E → ℝ} (cN : Continuous N)
    (matrixDef_390 : Continuous M) (hN : ∀ (t : ℝ) w, N (t • w) = t * t * N w) (hM : ∀ (t : ℝ) w, M (t • w) = t * M w)
    (p : ∀ w ≠ 0, 0 < N w) : ∃ C, ∀ w, N w ≤ M w → ‖w‖ ≤ C := by
  have p' : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < N u := fun u h => p u (Metric.ne_of_mem_sphere h one_ne_zero)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (matrixDef_390.continuousOn.div cN.continuousOn fun u h => (p' u h).ne')
  refine ⟨max C 0, fun w e => ?_⟩
  rcases (norm_nonneg w).eq_or_lt with z | z
  · exact z ▸ le_max_right _ _
  have s : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.ne']
  refine le_max_of_le_left (le_trans ((le_div_iff₀ (p' _ s)).2 ?_) (h ⟨_, s, rfl⟩))
  rw [hN, hM, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  exact mul_le_mul_of_nonneg_left e (inv_pos.2 z).le

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev polynomial_rings_eq_of_matrix_lem_166 : Matrix κ κ ℝ →+* Matrix κ κ ℂ := ofRealHom.mapMatrix
theorem matrix_eq_lem_936 (A : Matrix κ κ ℝ) : (polynomial_rings_eq_of_matrix_lem_166 A)ᴴ = polynomial_rings_eq_of_matrix_lem_166 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
def MatrixLinearNs1610 (q : Matrix κ κ ℂ) : Prop := ∃ R : Matrix κ κ ℂ, IsUnit R.det ∧ q = Rᴴ * R

open scoped MatrixOrder in
theorem matrix_eq_lem_36 {q : Matrix κ κ ℝ} (h : q.PosDef) : MatrixLinearNs1610 (polynomial_rings_eq_of_matrix_lem_166 q) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  exact ⟨polynomial_rings_eq_of_matrix_lem_166 B, by rw [← RingHom.map_det]; exact hB.map _, by rw [map_mul, matrix_eq_lem_936]; rfl⟩

def artin_galois_prop_of_ideal_lem_22 (q q' A : Matrix κ κ ℂ) : ℝ := (Aᴴ * (q * A * q')).trace.re

theorem matrix_linear_ne_zero_of_matrix_lem_14 {q q' : Matrix κ κ ℂ} (h : MatrixLinearNs1610 q) (h' : MatrixLinearNs1610 q') (A : Matrix κ κ ℂ) :
    0 ≤ artin_galois_prop_of_ideal_lem_22 q q' A ∧ (A ≠ 0 → 0 < artin_galois_prop_of_ideal_lem_22 q q' A) := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨R, r, rfl⟩ := h'
  have e : (Aᴴ * (Sᴴ * S * A * (Rᴴ * R))).trace = ((S * A * Rᴴ)ᴴ * (S * A * Rᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have p := nonneg_iff.1 (posSemidef_conjTranspose_mul_self (S * A * Rᴴ)).trace_nonneg
  rw [artin_galois_prop_of_ideal_lem_22, e]
  refine ⟨p.1, fun a => p.1.lt_of_ne fun z => a ?_⟩
  have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext z.symm p.2.symm)
  rwa [((isUnit_iff_isUnit_det _).2 (by rw [det_conjTranspose]; exact r.star)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 s).mul_right_eq_zero] at this

theorem norm_exists_of_matrix_inj_lem {n : ℕ} (ρ : (Fin n → ℂ) →ₗ[ℂ] Matrix κ κ ℂ) (j : Function.Injective ρ) {q q' : Matrix κ κ ℂ} (h : MatrixLinearNs1610 q)
    (h' : MatrixLinearNs1610 q') (X : Matrix κ κ ℂ) : ∃ C, ∀ w, artin_galois_prop_of_ideal_lem_22 q q' (ρ w) ≤ ((ρ w)ᴴ * X).trace.re → ‖w‖ ≤ C := by
  have c := ρ.continuous_of_finiteDimensional
  refine core_arithmetic_eq_lem_244 (continuous_re.comp (c.matrix_conjTranspose.matrix_mul
    ((continuous_const.matrix_mul c).matrix_mul continuous_const)).matrix_trace)
    (continuous_re.comp (c.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace) (fun t w => ?_) (fun t w => ?_)
    fun w a => (matrix_linear_ne_zero_of_matrix_lem_14 h h' _).2 fun z => a (j (z.trans ρ.map_zero.symm))
  · simp only [artin_galois_prop_of_ideal_lem_22, LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul, mul_assoc]
  · simp only [LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul]

theorem matrix_linear_eq_of_matrix_lem_750 {F : Type} [Field F] {e : Matrix κ κ F} (h : e * e = e) : e.trace = e.rank := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, p.trace]; rfl

theorem lin_indep_det_exists_of_matrix_lem {G : Matrix κ κ ℂ} (h : G.rank = Fintype.card κ) : G.det ≠ 0 := fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  have := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← h] at this
  exact a ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (add_eq_left.1 this)) v b)

theorem card_prod_ne_zero_lem {Y Y₀ A A₁ A₂ : Matrix κ κ ℂ} (s : Y * Y = -1) (s₀ : Y₀ * Y₀ = -1) (e : Y * A - A * Y = (2 : ℂ) • I • A)
    (e₁ : Y₀ * A - A * Y₀ = (2 : ℂ) • A₁) (e₂ : Y₀ * A₁ - A₁ * Y₀ = (2 : ℂ) • A₂) :
    (Y + Y₀) * A * (Y + Y₀) = (2 : ℂ) • (-A₂ - I • A₁) := by
  have a := congrArg (Y * ·) e
  have b := congrArg (· * Y) e
  have a₁ := congrArg (Y₀ * ·) e₁
  have b₁ := congrArg (· * Y₀) e₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, s, s₀, neg_mul, one_mul] at a a₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc A, s, s₀, mul_neg, mul_one] at b b₁
  have z : Y * A + A * Y = 0 := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
    show ((2 : ℂ) * I) • _ = ((2 : ℂ) * I) • _
    linear_combination (norm := module) -a - b)
  have l : Y * A = I • A := by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • z
  have r : A * Y = -(I • A) := by linear_combination (norm := module) z - l
  have y : Y * A * Y = A := by rw [eq_neg_of_add_eq_zero_left z, neg_mul, mul_assoc, s, mul_neg, mul_one, neg_neg]
  rw [add_mul, add_mul, mul_add, mul_add, y, l, mul_assoc Y₀ A Y, r, mul_neg, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) (-I) • e₁ - e₂ - (2 : ℂ)⁻¹ • a₁ + (2 : ℂ)⁻¹ • b₁

def card_abs_prod_le_lem (D : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (-(D * D) - I • D)

variable {D K : Matrix κ κ ℂ} {d : Type} {B : Matrix κ d ℂ}
theorem matrix_eq_lem_2892 (h : D ^ 3 = -D) : D * card_abs_prod_le_lem D = I • card_abs_prod_le_lem D := by
  rw [pow_three] at h
  simp only [card_abs_prod_le_lem, Matrix.mul_smul, mul_sub, mul_neg, h]
  match_scalars
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  · ring
theorem matrix_linear_lt_lem_34 (h : D * B = I • B) : card_abs_prod_le_lem D * B = B := by
  simp only [card_abs_prod_le_lem, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem polynomial_rings_eq_lem_2798 (k : Dᴴ * K + K * D = 0) (h : D * B = I • B) : Bᴴ * K * card_abs_prod_le_lem D = Bᴴ * K := by
  have e : Bᴴ * K * D = I • (Bᴴ * K) := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right k, Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
  simp only [card_abs_prod_le_lem, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem norm_le_of_matrix_lem_12 (A : Matrix κ κ ℝ) (p q : κ) : ‖A p q‖ ≤ 2 * ‖card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 A) p q‖ := by
  have e : A p q = -(2 * (card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 A) p q).im) := by
    rw [card_abs_prod_le_lem, ← map_mul]; generalize A * A = M; simp
  rw [e, norm_neg, norm_mul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two
end

variable {g n m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem matrix_eq_lem_1984 : polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_mem_lem_2370 L ℝ) = matrix_linear_mem_lem_2370 L ℂ := Matrix.ext fun _ _ => ofReal_intCast _
theorem matrix_linear_eq_zero_lem_98 : (matrix_linear_mem_lem_2370 L ℂ)ᴴ = matrix_linear_mem_lem_2370 L ℂ := by rw [← matrix_eq_lem_1984, matrix_eq_lem_936, matrix_eq_zero_lem_248]
theorem mvpolyPolySumDef_28 (x : Fin n → ℝ) : (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x))ᴴ * matrix_linear_mem_lem_2370 L ℂ + matrix_linear_mem_lem_2370 L ℂ * polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) = 0 := by
  rw [matrix_eq_lem_936, ← matrix_eq_lem_1984, ← map_mul, ← map_mul, ← map_add, matrix_eq_zero_lem_202, map_zero]
theorem convexMeasureDef_696 {x : Fin n → ℝ} (h : x ∈ matrix_linear_nonempty_lem_12 L) : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) ^ 3 = -polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) := by rw [← map_pow, h.1, map_neg]

theorem matrixMatrixDef_4 {x : Fin n → ℝ} {B : MatrixLinearNs718 L J₀} (h : IsFrame L J₀ x B) : ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B).det ≠ 0 := by
  obtain ⟨R, r, e⟩ := matrix_eq_lem_36 (connectedComponentIn_subset _ _ h.1).2
  have h2 : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) * of B = I • of B := h.2.1
  have : matrix_linear_mem_lem_2370 L ℂ * of B = Rᴴ * R * of B := by
    rw [← e, map_neg, map_mul, matrix_eq_lem_1984, two_smul, map_add, map_add, map_one, map_pow, sq, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg]
    congr 1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    match_scalars
    linear_combination 2 * I_mul_I
  refine lin_indep_det_exists_of_matrix_lem ?_
  rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul,
    rank_conjTranspose_mul_self, rank_mul_eq_right_of_isUnit_det _ _ r, h.2.2, Fintype.card_fin]

theorem matrix_linear_eq_lem_8126 {B : MatrixLinearNs718 L J₀} (h : IsFrame L J₀ J₀ B) :
    card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) = of B * (((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B)⁻¹ * ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ)) := by
  have p := connectedComponentIn_subset _ _ h.1
  have a := matrix_linear_lt_lem_34 (D := polynomial_rings_eq_of_matrix_lem_166 _) h.2.1
  have b := polynomial_rings_eq_lem_2798 (mvpolyPolySumDef_28 J₀) h.2.1
  have c := matrix_linear_lt_lem_34 (matrix_eq_lem_2892 (convexMeasureDef_696 p))
  have i := nonsing_inv_mul _ (matrixMatrixDef_4 h).isUnit
  rw [← Matrix.mul_assoc] at i
  have t := matrix_linear_eq_of_matrix_lem_750 (e := -(ad L ℝ J₀ * ad L ℝ J₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank ≤ (ad L ℝ J₀).rank := by rw [← mul_neg]; exact rank_mul_le_left _ _
  have submoduleDef_184 : (card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀))).trace.re = 2⁻¹ * (-(ad L ℝ J₀ * ad L ℝ J₀)).trace := by
    rw [card_abs_prod_le_lem, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  generalize ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B)⁻¹ = H at *
  generalize (of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ = E at *
  have u := congrArg re (matrix_linear_eq_of_matrix_lem_750 (e := card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) - of B * (H * E)) (by
    rw [mul_sub, sub_mul, sub_mul, c, ← Matrix.mul_assoc (card_abs_prod_le_lem _), a, Matrix.mul_assoc, Matrix.mul_assoc, b,
      Matrix.mul_assoc, ← Matrix.mul_assoc (H * E), i, Matrix.one_mul, sub_self, sub_zero]))
  rw [trace_sub, trace_mul_comm, i, trace_one, sub_re, submoduleDef_184, t, Fintype.card_fin, natCast_re, natCast_re] at u
  have v : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank = 2 * ((card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) - of B * (H * E)).rank + matrixLinearDef_510 L J₀) := by
    have : ((-(ad L ℝ J₀ * ad L ℝ J₀)).rank : ℝ) = 2 * ((card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) - of B * (H * E)).rank + matrixLinearDef_510 L J₀) := by
      linarith
    exact_mod_cast this
  have w : (card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) - of B * (H * E)).rank = 0 := by
    have : matrixLinearDef_510 L J₀ = (ad L ℝ J₀).rank / 2 := rfl
    omega
  exact sub_eq_zero.1 (toLin'.injective ((LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 w)).trans (map_zero _).symm))

variable (c : CombinatoricsGraphNs30 L J₀ g m)

theorem matrix_linear_eq_lem_646 (x : Fin n → ℝ) (w : Fin n → ℂ) :
    polynomial_rings_eq_of_matrix_lem_166 (c.matrixLinearDef_28 x) * contDef_18 ℂ c w - contDef_18 ℂ c w * polynomial_rings_eq_of_matrix_lem_166 (c.matrixLinearDef_28 x) = (2 : ℂ) • contDef_18 ℂ c (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) *ᵥ w) := by
  have e : polynomial_rings_eq_of_matrix_lem_166 (c.matrixLinearDef_28 x) = contDef_18 ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + submoduleZmodSubmoduleDef ℂ c fun i => c.t i := by
    rw [map_smul, abs_exists_lem_170]
    ext p q; simp [contDef_18, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply, Matrix.sum_apply]
  have a : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) = matrixDef_478 L ℂ fun i => x i := by
    ext p q; simp [← matrix_linear_eq_lem_13338, ad, Matrix.sum_apply]
  have := matrix_linear_eq_lem_2164 c ((2 : ℂ) • fun i => (x i : ℂ)) w (fun i => c.t i) 0
  rwa [map_zero, add_zero, ← e, matrix_linear_eq_lem_13338, map_smul, smul_mulVec, map_smul, ← a] at this

theorem matrix_linear_eq_lem_1318 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    MatrixLinearNs1610 (-(polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ) * polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ))) ∧ MatrixLinearNs1610 (-(polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ) * polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ))) ∧ polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ) * polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ) = -1 := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  have a := matrix_eq_lem_36 p
  rw [matrixMatrixDef_250, map_neg, map_mul] at a
  refine ⟨a, ?_, by rw [← map_mul, s, map_neg, map_one]⟩
  obtain ⟨R, r, e⟩ := a
  refine ⟨R * polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ), by rw [det_mul, ← RingHom.map_det]; exact r.mul ((isUnit_det_J _ _).map _), ?_⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, ← e, matrix_eq_lem_936, J_transpose, map_neg, neg_mul, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc, ← map_mul polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ), J_squared, map_neg, map_one, neg_mul, neg_mul, one_mul]

theorem sum_eq_lem_20 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} (h : c.ArtinGaloisNs2824 τ x) {w : Fin n → ℂ} (e : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) *ᵥ w = I • w) :
    artin_galois_prop_of_ideal_lem_22 (-(polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ) * polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 c.τ₀))) (-(polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 c.τ₀) * polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ))) (contDef_18 ℂ c w) ≤
      ((contDef_18 ℂ c w)ᴴ * (polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ) * (4 : ℂ) • contDef_18 ℂ c (card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) *ᵥ w) * polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ))).trace.re := by
  obtain ⟨a, b, s⟩ := matrix_linear_eq_lem_1318 l1 h.1.1
  obtain ⟨a₀, b₀, s₀⟩ := matrix_linear_eq_lem_1318 l1 c.mem
  have f := card_prod_ne_zero_lem s s₀ (A := contDef_18 ℂ c w) (by rw [h.2, matrix_linear_eq_lem_646, e, map_smul]) (by rw [(matrix_linear_mem_lem_1350 c l1).2, matrix_linear_eq_lem_646])
    (by rw [(matrix_linear_mem_lem_1350 c l1).2, matrix_linear_eq_lem_646])
  have : (4 : ℂ) • contDef_18 ℂ c (card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ J₀)) *ᵥ w) = (polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ) + polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 c.τ₀)) * contDef_18 ℂ c w * (polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 τ) + polynomial_rings_eq_of_matrix_lem_166 (artinGaloisDef_132 c.τ₀)) := by
    rw [f, card_abs_prod_le_lem, smul_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, map_smul, map_sub, map_neg, map_smul]
    module
  have p1 := (matrix_linear_ne_zero_of_matrix_lem_14 a b (contDef_18 ℂ c w)).1
  have p2 := (matrix_linear_ne_zero_of_matrix_lem_14 a₀ b (contDef_18 ℂ c w)).1
  have core_arithmetic_ne_zero_lem_70 := (matrix_linear_ne_zero_of_matrix_lem_14 a b₀ (contDef_18 ℂ c w)).1
  simp only [this, artin_galois_prop_of_ideal_lem_22, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_assoc, trace_add, add_re] at p1 p2 core_arithmetic_ne_zero_lem_70 ⊢
  linarith

theorem abs_le_lem_1718 (τ : ArtinGaloisNs1088 g) : 1 ≤ coeff_abs_eq_zero_lem τ ∧ ∀ p q, |artinGaloisDef_132 τ p q| ≤ coeff_abs_eq_zero_lem τ := by
  have e : coeff_abs_eq_zero_lem τ = 1 + ∑ q, ∑ p, artinGaloisDef_132 τ p q * artinGaloisDef_132 τ p q := rfl
  have z : ∀ q ∈ Finset.univ, 0 ≤ ∑ p, artinGaloisDef_132 τ p q * artinGaloisDef_132 τ p q := fun q _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨e ▸ le_add_of_nonneg_right (Finset.sum_nonneg z), fun p q => ?_⟩
  have := (Finset.single_le_sum (f := fun p => artinGaloisDef_132 τ p q * artinGaloisDef_132 τ p q) (fun p _ => mul_self_nonneg _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum z (Finset.mem_univ q))
  rw [e, abs_le]
  constructor <;> nlinarith

variable {c} {τ : ArtinGaloisNs1088 g} {x : Fin n → ℝ} {B₀ B : MatrixLinearNs718 L J₀}

theorem inj (l1 : coefficientNorm) (f : IsFrame L J₀ J₀ B₀) (h : c.ArtinGaloisNs2824 τ x) {W : Matrix (Fin n) (Fin n) ℂ}
    (e : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) * W = I • W) (z : (of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * W = 0) : W = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  obtain ⟨a₀, b₀, -⟩ := matrix_linear_eq_lem_1318 l1 c.mem
  have k := sum_eq_lem_20 c l1 h (w := W *ᵥ v) (by rw [mulVec_mulVec, e, smul_mulVec])
  rw [mulVec_mulVec, matrix_linear_eq_lem_8126 f, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ W, z, Matrix.mul_zero, Matrix.mul_zero,
    zero_mulVec, map_zero, smul_zero, mul_zero, zero_mul, mul_zero, trace_zero, zero_re] at k
  rw [zero_mulVec, lin_indep_inj_eq_lem_4 c ((not_not.1 fun a => k.not_gt ((matrix_linear_ne_zero_of_matrix_lem_14 a₀ b₀ _).2 a)).trans (map_zero _).symm)]

theorem IsCoreArithmeticEqPred2 (l1 : coefficientNorm) (f₀ : IsFrame L J₀ J₀ B₀) (h : c.ArtinGaloisNs2824 τ x) (f : IsFrame L J₀ x B)
    (e : (of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B = (of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀) :
    ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B).det • card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x)) =
      of B * (adjugate ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B) * ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ)) ∧
    ‖((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B).det‖ * ‖(((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x))) *
      of B₀).det‖ = ‖((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀).det‖ := by
  have h2 : polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x) * of B = I • of B := f.2.1
  have a := sub_eq_zero.1 (inj l1 f₀ h (W := card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x)) - of B * (((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀)⁻¹ *
    ((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x)))))
    (by rw [mul_sub, matrix_eq_lem_2892 (convexMeasureDef_696 (connectedComponentIn_subset _ _ f.1)), ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_sub])
    (by rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (of B), e, mul_nonsing_inv_cancel_left _ _ (matrixMatrixDef_4 f₀).isUnit, sub_self]))
  generalize ((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ x))) = U at a ⊢
  have b : (of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B * U = (of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ := by rw [Matrix.mul_assoc, ← a, polynomial_rings_eq_lem_2798 (mvpolyPolySumDef_28 x) h2]
  refine ⟨?_, ?_⟩
  · generalize (of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B = G at b ⊢
    rw [← b, ← Matrix.mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]
  · rw [← norm_mul, ← det_mul, ← Matrix.mul_assoc, b, ← e, ← norm_star, ← det_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, matrix_linear_eq_zero_lem_98, Matrix.mul_assoc]

variable (c) in
abbrev MatrixLinearNs1568 := {p : ArtinGaloisNs1088 g × (Fin n → ℝ) // c.ArtinGaloisNs2824 p.1 p.2}

theorem frames (l1 : coefficientNorm) (linear_recurrence_eq_lem_96 : IsFrame L J₀ J₀ B₀) {F : MatrixLinearNs1568 c → MatrixLinearNs718 L J₀} (hB : ∀ i, IsFrame L J₀ i.1.2 (F i) ∧
    (of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (F i) = (of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀) : LinearRecurrenceNatNs8 fun i => of (F i) := LinearRecurrenceNatNs8.coreArithmeticDef_34 fun p => LinearRecurrenceNatNs8.coreArithmeticDef_34 fun q => by
  obtain ⟨a₀, b₀, -⟩ := matrix_linear_eq_lem_1318 l1 c.mem
  obtain ⟨C, e⟩ := norm_exists_of_matrix_inj_lem (contDef_18 ℂ c) (lin_indep_inj_eq_lem_4 c) a₀ b₀
    (polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ) * (4 : ℂ) • contDef_18 ℂ c (of B₀ *ᵥ Pi.single q 1) * polynomial_rings_eq_of_matrix_lem_166 (J _ ℝ))
  refine (LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun i => e (of (F i) *ᵥ Pi.single q 1) ?_).map (continuous_apply p) fun i => by simp
  have k := sum_eq_lem_20 c l1 i.2 (w := of (F i) *ᵥ Pi.single q 1)
    (by rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ _) (hB i).1.2.1)
  rwa [mulVec_mulVec, matrix_linear_eq_lem_8126 linear_recurrence_eq_lem_96, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ (of (F i)), (hB i).2,
    nonsing_inv_mul _ (matrixMatrixDef_4 linear_recurrence_eq_lem_96).isUnit, Matrix.mul_one] at k

theorem IsAbsPropPred (h : J₀ ∈ matrix_linear_nonempty_lem_12 L) {z : MatrixLinearNs1568 c → ℂ} (submoduleDef_248 : LinearRecurrenceNatNs8 z) (mvpoly_poly_eq_lem_1628 : LinearRecurrenceNatNs8 fun i => z i • card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ i.1.2))) (k : ℕ) :
    ∃ C, ∀ i, ‖z i‖ ^ (k + 2) * coeff_abs_eq_zero_lem i.1.1 ≤ C := by
  have c1 := LinearRecurrenceNatNs8.matrix_linear_prop_of_matrix_inj_lem_2 (matrixDef_478 L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => matrix_linear_eq_zero_lem_210 h) (f := fun i => ‖z i‖ • i.1.2)
    (LinearRecurrenceNatNs8.coreArithmeticDef_34 fun p => LinearRecurrenceNatNs8.coreArithmeticDef_34 fun q => by
      obtain ⟨C, e⟩ := (mvpoly_poly_eq_lem_1628.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_12 _ p q) (norm_nonneg _))
  have h_card_le_hyp_142 := submoduleDef_248.map continuous_norm fun _ => rfl
  have abelianHeightsDef_244 := (h_card_le_hyp_142.sum_prod_mem_of_mvpoly_poly_lem c1).map (φ := fun p => (2 : ℝ) • contDef_18 ℝ c p.2 + p.1 • submoduleZmodSubmoduleDef ℝ c c.t)
    ((((contDef_18 ℝ c).continuous_of_finiteDimensional.comp continuous_snd).const_smul (2 : ℝ)).add
      (continuous_fst.smul continuous_const)) (f' := fun i => ‖z i‖ • artinGaloisDef_132 i.1.1) fun i => by
      dsimp only
      rw [map_smul, i.2.2, abs_exists_lem_170]
      module
  exact ((h_card_le_hyp_142.sum_prod_mem_of_mvpoly_poly_lem abelianHeightsDef_244).map (φ := fun p => p.1 ^ k * (p.1 ^ 2 + (p.2ᵀ * p.2).trace)) ((continuous_fst.pow _).mul
    ((continuous_fst.pow _).add (continuous_snd.matrix_transpose.matrix_mul continuous_snd).matrix_trace)) fun i => by
      dsimp only
      rw [transpose_smul, smul_mul_smul_comm, trace_smul, coeff_abs_eq_zero_lem, smul_eq_mul]
      ring).le

theorem submoduleDef_184 (τ : ArtinGaloisNs1088 g) : 0 < coeff_abs_eq_zero_lem τ := one_pos.trans_le (abs_le_lem_1718 τ).1

theorem sum_le_lem_4 {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin n) ℂ) (F : Matrix (Fin n) (Fin d) ℂ) :
    ∃ C, ∀ i : MatrixLinearNs1568 c, (coeff_abs_eq_zero_lem i.1.1)⁻¹ ^ (2 * d + 2) * ‖(H * (E * card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ i.1.2))) * F).det‖ ≤ C := by
  have cs : LinearRecurrenceNatNs8 fun i : MatrixLinearNs1568 c => (coeff_abs_eq_zero_lem i.1.1)⁻¹ := LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem fun i =>
    (Real.norm_of_nonneg (inv_pos.2 (submoduleDef_184 _)).le).trans_le (inv_le_one_of_one_le₀ (abs_le_lem_1718 _).1)
  have abelianHeightsDef_244 : LinearRecurrenceNatNs8 fun i : MatrixLinearNs1568 c => (coeff_abs_eq_zero_lem i.1.1)⁻¹ • artinGaloisDef_132 i.1.1 :=
    LinearRecurrenceNatNs8.coreArithmeticDef_34 fun p => LinearRecurrenceNatNs8.coreArithmeticDef_34 fun q => LinearRecurrenceNatNs8.exp_eventually_of_matrix_lem (C := 1) fun i => by
      rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (submoduleDef_184 _)).le]
      exact (inv_mul_le_one₀ (submoduleDef_184 _)).2 ((abs_le_lem_1718 _).2 p q)
  generalize hs : (fun i : MatrixLinearNs1568 c => (coeff_abs_eq_zero_lem i.1.1)⁻¹) = s at cs
  simp only [show ∀ i : MatrixLinearNs1568 c, (coeff_abs_eq_zero_lem i.1.1)⁻¹ = s i from congrFun hs] at abelianHeightsDef_244 ⊢
  have c2 := LinearRecurrenceNatNs8.matrix_linear_prop_of_matrix_inj_lem_2 (contDef_18 ℝ c) (lin_indep_inj_eq_lem_4 c) (f := fun i => s i • i.1.2) ((cs.sum_prod_mem_of_mvpoly_poly_lem abelianHeightsDef_244).map
    (φ := fun p => (2 : ℝ)⁻¹ • (p.2 - p.1 • submoduleZmodSubmoduleDef ℝ c c.t))
    ((continuous_snd.sub (continuous_fst.smul continuous_const)).const_smul (2 : ℝ)⁻¹) fun i => by
      dsimp only
      rw [map_smul, i.2.2, abs_exists_lem_170]
      module)
  have matrix_linear_eq_lem_12938 := c2.map ((matrixDef_478 L ℝ).continuous_of_finiteDimensional.matrix_map continuous_ofReal)
    (f' := fun i => (s i : ℂ) • polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ i.1.2)) fun i => by
      rw [map_smul]
      exact Matrix.ext fun _ _ => (ofReal_mul _ _).symm
  have combinatoricsGraphDef_634 := (cs.sum_prod_mem_of_mvpoly_poly_lem matrix_linear_eq_lem_12938).map (φ := fun p => (2 : ℂ)⁻¹ • (-(p.2 * p.2) - ((p.1 : ℂ) * I) • p.2))
    (((continuous_snd.matrix_mul continuous_snd).neg.sub (((continuous_ofReal.comp continuous_fst).mul
      continuous_const).smul continuous_snd)).const_smul (2 : ℂ)⁻¹)
    (f' := fun i => (s i : ℂ) ^ 2 • card_abs_prod_le_lem (polynomial_rings_eq_of_matrix_lem_166 (ad L ℝ i.1.2))) fun i => by
      dsimp only
      rw [smul_mul_smul_comm, card_abs_prod_le_lem]
      module
  exact ((cs.sum_prod_mem_of_mvpoly_poly_lem combinatoricsGraphDef_634).map (φ := fun p => p.1 ^ 2 * ‖(H * (E * p.2) * F).det‖) ((continuous_fst.pow _).mul
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_snd)).matrix_mul
      continuous_const).matrix_det.norm) fun i => by
      dsimp only
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, norm_mul, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, Fintype.card_fin]
      ring).le

theorem nu_2 (l1 : coefficientNorm) (hp : IsPolynomialRingsExistsPred100) : IsDetNormEqPred := fun g n m L J₀ c h B hB => by
  have linear_recurrence_eq_lem_96 := (hB _ _ (matrix_linear_mem_lem_1350 c l1)).1
  have γ := norm_pos_iff.2 (matrixMatrixDef_4 linear_recurrence_eq_lem_96)
  have t2 := fun i : MatrixLinearNs1568 c => IsCoreArithmeticEqPred2 l1 linear_recurrence_eq_lem_96 i.2 (hB _ _ i.2).1 (hB _ _ i.2).2
  have artinGaloisDef_92 := frames l1 linear_recurrence_eq_lem_96 fun i : MatrixLinearNs1568 c => hB _ _ i.2
  have IsSumEqPred54 : Continuous fun F : Matrix (Fin n) (Fin (matrixLinearDef_510 L J₀)) ℂ => Fᴴ * matrix_linear_mem_lem_2370 L ℂ :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_const
  have cG := IsSumEqPred54.matrix_mul continuous_id'
  obtain ⟨C₁, e₁⟩ := IsAbsPropPred h (artinGaloisDef_92.map cG.matrix_det fun _ => rfl)
    (artinGaloisDef_92.map (continuous_id'.matrix_mul (cG.matrix_adjugate.matrix_mul IsSumEqPred54)) fun i => (t2 i).1) (2 * matrixLinearDef_510 L J₀)
  obtain ⟨C₂, e₂⟩ := sum_le_lem_4 (c := c) ((of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B c.τ₀))⁻¹ ((of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ) (of (B c.τ₀))
  refine ⟨max C₁ (C₂ / ‖((of (B c.τ₀))ᴴ * matrix_linear_mem_lem_2370 L ℂ * of (B c.τ₀)).det‖), 2 * matrixLinearDef_510 L J₀ + 2, by omega, fun τ hτ => ?_⟩
  obtain ⟨x, -, o⟩ := hp g n m L J₀ c h τ hτ
  have p := norm_pos_iff.2 (matrixMatrixDef_4 (hB _ _ o).1)
  have q := pow_pos (submoduleDef_184 τ) (2 * matrixLinearDef_510 L J₀ + 2)
  refine ⟨p, ?_, le_max_of_le_left (e₁ ⟨(τ, x), o⟩)⟩
  have e := e₂ ⟨(τ, x), o⟩
  rw [inv_pow, inv_mul_le_iff₀ q] at e
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p q).le)
  rw [div_mul_eq_mul_div, one_le_div γ, mul_left_comm, mul_comm C₂]
  exact (t2 ⟨(τ, x), o⟩).2.symm.trans_le (mul_le_mul_of_nonneg_left e p.le)

end MatrixLinearNs642.MatrixLinearNs2792
