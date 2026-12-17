import Proofs.Matrix.MatrixDetTraceEq37
import Proofs.Polynomial.PolyMatrixDet91
import Proofs.Matrix.MatrixDetFinrankEq26
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Matrix.MatrixComplexContinuous3

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_2941 aux_lem_18853 aux_lem_15994 aux_sym_9137 aux_sym_9136 AuxNs143)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
variable {g M : ℕ} {τ : aux_sym_3628 g} {S : Matrix (aux_sym_6975 g) (Fin g) ℝ} {β : ℝ}

def aux_sym_5128 (S : Matrix (aux_sym_6975 g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (aux_sym_6975 g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def aux_sym_4202 (τ : aux_sym_3628 g) (S : Matrix (aux_sym_6975 g) (Fin g) ℝ) : ℝ := (Sᵀ * aux_sym_9137 τ * S).det
def aux_sym_874 (τ : aux_sym_3628 g) (S : Matrix (aux_sym_6975 g) (Fin g) ℝ) : ℂ := (aux_sym_9036 τ * S.map ofReal).det
def aux_sym_344 (M : ℕ) (τ : aux_sym_3628 g) : ℝ := (‖aux_sym_9136 M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem aux_lem_30934 (τ : aux_sym_3628 g) : τ = aux_sym_267 (τ.map re) + I • aux_sym_267 (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem aux_sym_7356 (h : τ ∈ aux_sym_5808 g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : aux_sym_4202 τ S * (τ.map im).det = ‖aux_sym_874 τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have aux_sym_2778 := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have aux_sym_10903 : (τ.map re)ᵀ = τ.map re := h.1.map _
  have aux_sym_4960 : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := aux_lem_30934 τ
  rw [aux_sym_4202, aux_sym_874, aux_sym_9137, aux_sym_822, ← fromRows_toRows S, aux_sym_9036, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = aux_sym_267 (A - X * B) - I • aux_sym_267 (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (aux_sym_267 a - I • aux_sym_267 b)ᴴ = aux_sym_267 aᵀ + I • aux_sym_267 bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [aux_sym_9078.AuxNs6879.eq_of_matrix_lem_385]
  have aux_sym_7858 : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (aux_sym_267 a + I • aux_sym_267 b) * aux_sym_267 Z * (aux_sym_267 d - I • aux_sym_267 e) =
      aux_sym_267 (a * Z * d + b * Z * e) + I • aux_sym_267 (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have aux_sym_755 := congrArg det (aux_sym_7858 (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (aux_sym_267 a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, aux_sym_10903, aux_sym_4960,
    mul_assoc Bᵀ Y, aux_sym_2778, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at aux_sym_755
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast aux_sym_755]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem aux_lt_lem_475 (h : τ ∈ aux_sym_5808 g) (l : aux_sym_5128 S) : 0 < aux_sym_4202 τ S :=
  (((aux_lem_18853 g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ aux_sym_5808 g) (l : aux_sym_5128 S) (aux_sym_3389 : 0 < β) (b : ∀ i j, |(aux_sym_822 τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (aux_sym_6975 g) ^ 2 + 1) * β) ^ g * aux_sym_4202 τ S := by
  obtain ⟨a1, -, a2, -⟩ := (aux_lem_18853 g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (aux_sym_6975 g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : aux_sym_9137 τ * (aux_sym_822 τ * J (Fin g) ℝ) = -1 := by rw [aux_sym_9137, neg_mul, mul_assoc, ← mul_assoc (aux_sym_822 τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize aux_sym_822 τ * J (Fin g) ℝ = N at b e
  have aux_sym_6886 : (t • aux_sym_9137 τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have aux_sym_5270 : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have aux_sym_5336 : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (aux_sym_6975 g) • Fintype.card (aux_sym_6975 g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [aux_sym_5270 i, aux_sym_5270 j, sq_nonneg (v i + v j)], by
        nlinarith [aux_sym_5270 i, aux_sym_5270 j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) aux_sym_3389.le
    have aux_sym_5555 := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have aux_sym_3657 : (N *ᵥ v) ⬝ᵥ aux_sym_9137 τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (aux_sym_9137 τ)ᵀ = aux_sym_9137 τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have aux_sym_9236 : 0 ≤ β * v ⬝ᵥ v := mul_nonneg aux_sym_3389.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, aux_sym_3657, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at aux_sym_5336 aux_sym_5555 ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (det_eq_zero_of_matrix_lem_6 _ _ p (aux_sym_6886.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem det_le_lem_6 {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : aux_sym_3628 g) S, AuxNs143 c τ → aux_sym_5128 S → ε ≤ aux_sym_4202 τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (aux_sym_6975 g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have aux_sym_6886 : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → aux_sym_3628 g := fun ζ => aux_sym_267 (τ.map re) + I • aux_sym_267 Y + ζ • aux_sym_267 (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_385, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ aux_sym_5808 g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map aux_sym_6886.1 _).smul _), s1 ζ ▸ p.add_posSemidef (aux_sym_6886.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.det_aux (aux_sym_9036 (σ 0) * S.map ofReal) (fromCols 0 (-aux_sym_267 (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = aux_sym_874 (σ ζ) S := fun ζ => by
    have : aux_sym_9036 (σ ζ) = aux_sym_9036 (σ 0) + ζ • fromCols 0 (-aux_sym_267 (τ.map im - Y)) := by
      ext i (j | j) <;> simp [aux_sym_9036, σ, -map_sub, add_comm]
    rw [hq, aux_sym_874, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := aux_sym_10665.Y.mono q fun ζ z o => (mul_pos (aux_lt_lem_475 (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [aux_sym_7356 (s2 ζ z) l.1, ← hq, o]; simp)
  have aux_sym_7098 := s1 0
  rw [zero_im, zero_smul, add_zero] at aux_sym_7098
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (aux_lem_30934 τ).symm] at k
  rw [aux_sym_7356 r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← aux_sym_7356 (s2 0 le_rfl) l.1, aux_sym_7098, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [aux_sym_822, aux_sym_7098, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, aux_sym_9078.AuxNs6879.eq_of_matrix_lem_385]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem aux_mem_lem_2394 (γ : aux_sym_9078.aux_sym_5458 g) (h : τ ∈ aux_sym_5808 g) : aux_sym_9078.aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨l1, aux_sym_1247, -, aux_sym_3490⟩ := aux_lem_15994 g
  exact l1 _ τ ▸ ((aux_sym_3490 _ (aux_sym_1247 γ).1).2 τ h).1
theorem aux_decl_565 (γ : aux_sym_9078.aux_sym_5458 g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem aux_lem_970 (γ : aux_sym_9078.aux_sym_5458 g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem aux_sym_5128.aux_sym_47 (l : aux_sym_5128 S) (γ : aux_sym_9078.aux_sym_5458 g) : aux_sym_5128 (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← aux_decl_565 γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← aux_lem_970 (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem aux_eq_lem_12025 (γ : aux_sym_9078.aux_sym_5458 g) (h : τ ∈ aux_sym_5808 g) : aux_sym_4202 (aux_sym_9078.aux_sym_47 γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = aux_sym_4202 τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * aux_sym_822 τ = aux_sym_822 (aux_sym_9078.aux_sym_47 γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (aux_sym_9078.AuxNs6879.aux_eq_lem_1907 aux_lem_15994 γ h).2
  rw [aux_sym_4202, aux_sym_4202, aux_sym_9137, aux_sym_9137]
  nth_rw 2 [← aux_decl_565 γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : aux_sym_9078.AuxNs5727 g M 𝒯)
include L
theorem aux_eq_lem_9802 (γ : aux_sym_9078.aux_sym_5458 g) (h : τ ∈ aux_sym_5808 g) : aux_sym_344 M (aux_sym_9078.aux_sym_47 γ.1 τ) = aux_sym_344 M τ := by
  have d := (((aux_lem_15994 g).2.1 γ).2 τ h).1
  have v := R.aux_sym_10069 (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := aux_sym_9078.aux_sym_47 γ.1 τ) (W := aux_sym_9078.den γ.1 τ) (by
    rw [show aux_sym_267 (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, aux_sym_1179, aux_sym_1179, fromRows_mul, aux_sym_9078.aux_sym_47,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, aux_sym_9078.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (aux_decl_565 γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (aux_mem_lem_2394 γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [aux_sym_344, aux_sym_344, (aux_sym_9078.aux_lem_5356 g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem aux_decl_818 : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ aux_sym_5808 g, (∀ S, aux_sym_5128 S → ε ≤ aux_sym_344 M τ * aux_sym_4202 τ S) ∧
    ∀ β > 0, (∀ i j, |(aux_sym_822 τ * J (Fin g) ℝ) i j| ≤ β) → aux_sym_344 M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, aux_sym_3555, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := det_le_lem_6 (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (aux_sym_6975 g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := aux_sym_3555 τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((aux_sym_9078.aux_lem_18559 g).2.1 _ _ _ c0 l r)
  rw [← aux_eq_lem_9802 L γ m, aux_sym_344]
  refine ⟨fun S s => ?_, fun β aux_sym_3389 k => ?_⟩
  · rw [← aux_eq_lem_12025 γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.aux_sym_47 γ)) e0.le (by positivity)
  have s : aux_sym_5128 (fromRows 1 0 : Matrix (aux_sym_6975 g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have aux_sym_5336 := low m (s.aux_sym_47 γ⁻¹) aux_sym_3389 k
  have aux_sym_5555 := aux_sym_7356 r.1 s.1
  rw [← aux_eq_lem_12025 γ m, aux_lem_970] at aux_sym_5336
  rw [show aux_sym_874 _ _ = 1 by simp [aux_sym_874, aux_sym_9036, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at aux_sym_5555
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le aux_sym_5336).trans_eq (by rw [mul_assoc, aux_sym_5555, mul_one])) r.1.2.det_pos.le (by positivity)

end aux_sym_6671.aux_sym_10278.U
