import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def complexDef_267 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def complexDef_523 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def aux_sym_7328 (H v : 𝔸) : Prop := complexDef_267 H * v * (1 - complexDef_267 H) = 0 ∧ (1 - complexDef_523 H) * v * complexDef_523 H = 0

theorem aux_eq_lem_2701 (h : H * H * H = H) : H * complexDef_523 H = -complexDef_523 H := by
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem aux_eq_lem_1232 (h : H * H * H = H) : H * complexDef_267 H = complexDef_267 H := by
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem aux_decl_171 (h : H * H * H = H) (e : H * W - W * H = -W) : W * complexDef_523 H = 0 ∧ complexDef_267 H * W = 0 ∧ W ^ 3 = 0 := by
  have aux_sym_5336 : W * complexDef_523 H = 0 := by
    linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have aux_sym_5555 : W * W * H = W * W := by
    linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * aux_sym_5336 - aux_sym_5336 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨aux_sym_5336, ?_, ?_⟩
  · linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * aux_sym_5555 - aux_sym_5555 * W + W * W * e
theorem aux_sym_4638 (h : H * H * H = H) (e : H * H' - H' * H = H - H') : complexDef_267 H * complexDef_267 H' = complexDef_267 H ∧ complexDef_523 H' * complexDef_523 H = complexDef_523 H := by
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := aux_decl_171 (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : complexDef_267 H * H' = complexDef_267 H := by
    linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) aux_sym_5555 + (2 : ℂ)⁻¹ • h
  have b : H' * complexDef_523 H = -complexDef_523 H := by
    linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) aux_sym_5336 + (2 : ℂ)⁻¹ • h
  generalize complexDef_267 H = P at a ⊢
  generalize complexDef_523 H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem aux_sym_2220 (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem aux_sym_7328.aux_sym_79 (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : aux_sym_7328 H v) : aux_sym_7328 H' v := by
  obtain ⟨f1, f2⟩ := aux_sym_4638 h e
  obtain ⟨aux_sym_2616, aux_sym_9157⟩ := aux_sym_4638 h' (aux_sym_2220 e)
  constructor
  · linear_combination (norm := noncomm_ring) complexDef_267 H' * k.1 * (1 - complexDef_267 H') - aux_sym_2616 * v * (1 - complexDef_267 H') - complexDef_267 H' * complexDef_267 H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - complexDef_523 H') * k.2 * complexDef_523 H' - (1 - complexDef_523 H') * v * aux_sym_9157 - f2 * v * complexDef_523 H * complexDef_523 H'
theorem aux_eq_lem_15690 (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem aux_eq_lem_10122 (e : g' * g = 1) : complexDef_267 (g * H * g') = g * complexDef_267 H * g' := by
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem aux_eq_lem_11307 (e : g' * g = 1) : complexDef_523 (g * H * g') = g * complexDef_523 H * g' := by
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem aux_iff_lem_593 (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : aux_sym_7328 (g * H * g') v ↔ aux_sym_7328 H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [aux_sym_7328, aux_sym_7328, aux_eq_lem_10122 e, aux_eq_lem_11307 e, ← z (complexDef_267 H * _ * _), ← z ((1 - complexDef_523 H) * _ * _)]
  generalize complexDef_267 H = P
  generalize complexDef_523 H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def aux_sym_7377 (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem aux_eq_lem_1726 {A : 𝔸} (h : A ^ 3 = 0) : aux_sym_7377 A * aux_sym_7377 (-A) = 1 := by
  simp only [aux_sym_7377]
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem aux_eq_lem_7702 {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : aux_sym_7377 (A + B) = aux_sym_7377 A * aux_sym_7377 B := by
  simp only [aux_sym_7377]
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem complex_eq_lem_411 {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    aux_sym_7377 A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * aux_sym_7377 A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [aux_sym_7377]
  linear_combination (norm := (simp only [complexDef_267, complexDef_523, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end aux_sym_6671.L
