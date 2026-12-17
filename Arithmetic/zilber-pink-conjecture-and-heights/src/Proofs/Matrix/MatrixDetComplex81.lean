import Proofs.Matrix.MatrixDetTraceEq37
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_10665.P (aux_sym_8370 aux_eq_lem_1843 aux_decl_255 aux_lt_lem_909 aux_sym_4150 det_complex_eq_lem_14 aux_sym_92 E aux_lem_5700 aux_decl_406)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x x' y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}
variable (h : aux_sym_8690 D l r τ B q)
include h
omit h in
theorem aux_lem_26179 (k : aux_sym_8323) : AuxNs4903 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (aux_sym_4831 D (aux_sym_1372 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AuxStruct23.aux_sym_5811 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := aux_sym_5181 h k (aux_sym_2528 (τ y))
  have aux_sym_5270 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(aux_decl_156 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.aux_sym_9256 (aux_sym_6806 D y) x ^ p,
    aux_sym_10665.P.aux_lem_2751 ((AuxStruct23.aux_sym_5811 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AuxStruct23.aux_sym_5811 D).pow_mem f1 b)) (aux_sym_4852 _) aux_sym_5270 p, fun x hx => ?_⟩
  obtain ⟨ρ, aux_sym_9724, -, n1, aux_sym_6544⟩ := det_norm_le_lem_2 h hx hy
  have aux_sym_3129 := (aux_sym_178 h hy).2.det_pos
  have aux_sym_6713 := aux_decl_187 hy.1
  have aux_sym_5336 := norm_pos_iff.2 (aux_sym_5270 x hx.1)
  replace aux_sym_6544 := congrArg (· ^ b) aux_sym_6544
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast aux_sym_9724.le, e, Real.rpow_natCast] at n1 aux_sym_6544
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.aux_sym_9256 (aux_sym_6806 D y) x‖ ^ 2) ^ p * aux_sym_6544 - (‖(τ x - aux_sym_2528 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : aux_sym_8323) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.aux_sym_8435 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end aux_sym_6671.aux_sym_10278.R
