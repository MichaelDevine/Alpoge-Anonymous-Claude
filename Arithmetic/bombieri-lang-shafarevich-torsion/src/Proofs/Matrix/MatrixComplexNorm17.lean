import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixComplexDerivEq9
import Proofs.Measure.MeasurableMeasureIntegrable6

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_lem_229 (h : aux_sym_4990 Ω) (z : Fin g → ℂ) :
    Summable fun l : Fin g → ℤ => ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)) := by
  obtain ⟨c, c₀, hc⟩ := sum_le_of_matrix_lem h.2
  exact Summable.of_norm_bounded (exp_sum_lem_2.mul_left _) fun l => complex_norm_le_of_matrix_lem_8 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := z)
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l

def aux_sym_10333 (i : Fin g) : {m : Fin g → ℤ // m i = 0} × ℤ ≃ (Fin g → ℤ) where
  toFun p := p.1.1 + Pi.single i p.2
  invFun l := (⟨l - Pi.single i (l i), by simp⟩, l i)
  left_inv p := by ext <;> simp [p.1.2]
  right_inv l := by simp

theorem eq_of_complex_lem_1080 (h : Ω.IsSymm) (i : Fin g) (x : Fin g → ℂ) : x ⬝ᵥ Ω *ᵥ Pi.single i 1 = (Ω *ᵥ x) i := by
  rw [eq_of_complex_lem_972 h, single_one_dotProduct]

theorem complex_sum_eq_zero_lem (h : aux_sym_4990 Ω) (z : Fin g → ℂ) (i : Fin g) : aux_sym_153 Ω z = ∑' m : {m : Fin g → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (Ω *ᵥ fun j => (m.1 j : ℂ)) i) (Ω i i) := by
  rw [AuxNs2092.K.aux_sym_153, ← (aux_sym_10333 i).tsum_eq]
  refine ((aux_sym_10333 i).summable_iff.2 (complex_lem_229 h z)).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (fun j => (aux_sym_10333 i (m, k) j : ℂ)) = (fun j => (m.1 j : ℂ)) + (k : ℂ) • Pi.single i 1 := by
    ext j
    by_cases e : j = i <;> simp [aux_sym_10333, e]
  rw [Function.comp_apply, e, jacobiTheta₂_term, ex, ex, ← Complex.exp_add]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    eq_of_complex_lem_1080 h.1, single_one_dotProduct, smul_eq_mul, two_nsmul, Pi.add_apply, Pi.smul_apply]
  simp only [mulVec_single_one, col_apply]
  congr 1
  push_cast
  ring

theorem complex_norm_ne_zero_lem_3 (s : aux_sym_4990 Ω) (i : Fin g) : ∃ (Ω' : _) (c : ℂ), aux_sym_4990 Ω' ∧ ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ ∀ a : V (Fin g),
    aux_sym_4578 Ω' a = c * aux_sym_4578 Ω (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i)) := by
  obtain ⟨τ, t⟩ : ∃ τ, τ = Ω i i := ⟨_, rfl⟩
  have τ₁ : 0 < τ.im := t ▸ s.2.diag_pos (i := i)
  have τ₀ : τ ≠ 0 := by
    rintro rfl
    simp at τ₁
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℂ, e = Pi.single i 1 := ⟨_, rfl⟩
  have e₁ : ∀ x, x ⬝ᵥ e = x i := fun x => by rw [he, dotProduct_single_one]
  have e₁' : ∀ x, e ⬝ᵥ x = x i := fun x => by rw [he, single_one_dotProduct]
  have e₂ : ∀ x, x ⬝ᵥ Ω *ᵥ e = (Ω *ᵥ x) i := fun x => by rw [he, eq_of_complex_lem_1080 s.1]
  have e₃ : e i = 1 := by simp [he]
  have e₄ : (Ω *ᵥ e) i = τ := by simp [he, t]
  obtain ⟨W, w⟩ : ∃ W, W = Ω - τ⁻¹ • vecMulVec (Ω *ᵥ e - e) (Ω *ᵥ e - e) - (2 : ℂ) • vecMulVec e e := ⟨_, rfl⟩
  have w₁ : ∀ x, W *ᵥ x = Ω *ᵥ x - (((Ω *ᵥ x) i - x i) / τ) • (Ω *ᵥ e - e) - (2 * x i) • e := fun x => by
    rw [w, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_comm _ x, dotProduct_sub, e₂, e₁, e₁']
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have w₂ : W i i = -1 / τ := by
    simp only [w, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, e₃, e₄, ← t, smul_eq_mul]
    field_simp
    ring
  have y : W.IsSymm := by
    rw [IsSymm, w]
    simp only [transpose_sub, transpose_smul, transpose_vecMulVec, s.1.eq]
  have S : aux_sym_4990 W := by
    refine ⟨y, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => congrArg Complex.im (y.apply j k))
      fun x x₀ => ?_⟩
    have q : ∀ (A : Matrix (Fin g) (Fin g) ℂ) x, star x ⬝ᵥ A.map Complex.im *ᵥ x = (aux_sym_822 x ⬝ᵥ A *ᵥ aux_sym_822 x).im :=
      fun A x => by rw [eq_of_complex_lem_647, aux_eq_lem_14910, star_trivial]
    obtain ⟨l, hl⟩ : ∃ l, (Ω *ᵥ aux_sym_822 x) i = x i - l * τ := ⟨(x i - (Ω *ᵥ aux_sym_822 x) i) / τ, by field_simp; ring⟩
    have c : aux_sym_822 (x + l.re • Pi.single i 1) = aux_sym_822 x + (l.re : ℂ) • e := by
      ext j
      by_cases e : j = i <;> simp [aux_sym_822, he, e]
    have k : star x ⬝ᵥ W.map Complex.im *ᵥ x = star (x + l.re • Pi.single i 1) ⬝ᵥ Ω.map Complex.im *ᵥ
        (x + l.re • Pi.single i 1) + l.im ^ 2 * τ.im := by
      rw [q, q, c, w₁]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_sub, e₁, e₁', e₂, e₄, hl, smul_eq_mul, show aux_sym_822 x i = x i from rfl, sub_sub_cancel_left, neg_div,
        mul_div_cancel_right₀ _ τ₀, Pi.add_apply, Pi.smul_apply]
      simp
      ring
    rw [k]
    by_cases b : l.im = 0
    · rw [b, sq, mul_zero, zero_mul, add_zero]
      refine s.2.dotProduct_mulVec_pos fun z => x₀ ?_
      rw [z, AuxNs824.aux_eq_zero_lem_647, eq_comm, add_eq_zero_iff_eq_neg] at c
      have : l = l.re := Complex.ext rfl (by simpa using b)
      rw [c, ← this, mulVec_neg, mulVec_smul, Pi.neg_apply, Pi.smul_apply, e₄, smul_eq_mul, eq_sub_iff_add_eq,
        neg_add_cancel, eq_comm, Complex.ofReal_eq_zero] at hl
      have := congrFun z i
      simp only [Pi.add_apply, hl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add,
        Pi.zero_apply] at this
      simpa [this] using z
    · have := s.2.posSemidef.dotProduct_mulVec_nonneg (x + l.re • Pi.single i 1)
      positivity
  have c₀ : (-Complex.I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [τ₀]
  have aux_sym_5344 : ∀ z, aux_sym_153 W (z - (z i / τ) • (Ω *ᵥ e - e)) =
      (-Complex.I * τ) ^ (1 / 2 : ℂ) * ex (z i ^ 2 / τ) * aux_sym_153 Ω z := fun z => by
    rw [complex_sum_eq_zero_lem S _ i, complex_sum_eq_zero_lem s _ i, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have m₀ : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
    generalize (fun j => (m.1 j : ℂ)) = m at m₀
    rw [w₂, ← t, jacobiTheta₂_functional_equation _ τ, w₁]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, e₁, e₂, e₃, e₄, m₀, smul_eq_mul, two_nsmul,
      Pi.sub_apply, Pi.smul_apply, ex]
    generalize (-Complex.I * τ) ^ (1 / 2 : ℂ) = c at c₀
    have : ∀ a b d j : ℂ, c * a * (b * (1 / c * d * j)) = a * b * d * j := fun _ _ _ _ => by field_simp
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> field_simp <;> ring
  refine ⟨W, _, S, ?_, c₀, fun a => ?_⟩
  · rw [← norm_pow, ← Complex.cpow_nat_mul, ← t]
    simp
  have p₁ : aux_sym_822 (Function.update a.1 i (a.2 i)) = aux_sym_822 a.1 + (aux_sym_822 a.2 i - aux_sym_822 a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [aux_sym_822, he, e]
  have p₂ : aux_sym_822 (Function.update a.2 i (-a.1 i)) = aux_sym_822 a.2 - (aux_sym_822 a.2 i + aux_sym_822 a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [aux_sym_822, he, e]
  simp only [aux_sym_4578, aux_sym_5201, p₁, p₂]
  generalize aux_sym_822 a.1 = p
  generalize aux_sym_822 a.2 = q
  obtain ⟨z, hz⟩ : ∃ z, z = Ω *ᵥ (p + (q i - p i) • e) + (q - (q i + p i) • e) := ⟨_, rfl⟩
  have z₁ : z i = (Ω *ᵥ p) i - p i + (q i - p i) * τ := by
    simp only [hz, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e₃, e₄, smul_eq_mul]
    ring
  have z₂ : W *ᵥ p + q = z - (z i / τ) • (Ω *ᵥ e - e) := by
    rw [z₁, add_div, mul_div_cancel_right₀ _ τ₀, w₁, hz, mulVec_add, mulVec_smul]
    module
  rw [← hz, z₂, aux_sym_5344, mul_assoc, mul_left_comm, ← mul_assoc (ex _), ← eq_of_complex_lem_376]
  congr 3
  simp only [add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, e₁, e₁', e₂, smul_eq_mul, z₁]
  field_simp
  ring

end aux_sym_4240.K.aux_sym_2504

end
