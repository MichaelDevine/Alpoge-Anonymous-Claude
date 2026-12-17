import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix aux_sym_1701

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_lem_26483 (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← eq_of_complex_lem_414, ← aux_eq_lem_6007 q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem aux_lem_21206 {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := aux_eq_lem_5543 l l'
  rw [← h₂, ← h₄, aux_eq_lem_6377, aux_eq_lem_9227] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have aux_sym_3336 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert aux_lem_26483 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem complex_eq_lem_380 (h : aux_sym_4990 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : aux_sym_6119 (Fin g) 2) :
    ∃ (u : ℂ) (r : aux_sym_6119 (Fin g) M), IsOfFinOrder u ∧ aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) (aux_decl_185 M l) = u * aux_sym_1156 M Ω r := by
  obtain ⟨n, r, e⟩ := eq_of_matrix_complex_lem_154 h M₀ hM l b
  refine ⟨_, r, ?_, (aux_eq_lem_13289 h _ b).symm.trans e⟩
  rw [← eq_of_complex_lem_414]
  simpa using aux_lem_26483 (n * (1 / M ^ (2 : ℕ)))

theorem sum_eq_lem_25 (h : aux_sym_4990 Ω) (c : aux_sym_6119 (Fin g) 8) :
    aux_sym_1156 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * aux_sym_3115 Ω c := by
  have e := aux_eq_lem_13289 h 0 c
  simp only [aux_sym_79, aux_eq_zero_lem_719, zero_add, Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul, aux_sym_296, aux_sym_288, of_apply] at e
  simp only [aux_sym_1156, ← e, aux_sym_3864, ex, Option.elim, one_mul, ← tsum_mul_left, aux_sym_3115]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [aux_sym_283, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [aux_sym_822]; push_cast; ring

theorem complex_sum_eq_lem_29 (h : aux_sym_4990 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : aux_sym_6119 (Fin g) M) :
    ∃ (u : aux_sym_6119 (Fin g) 2 → ℂ) (s : _ → aux_sym_6119 (Fin g) M) (t : _ → aux_sym_6119 (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * aux_sym_1156 M Ω r ^ 4 = ∑ d, u d * (aux_sym_1156 M Ω (s d) * aux_sym_3115 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : aux_sym_6119 (Fin g) 2 → ℚ, ∀ a : Fin 4 → aux_sym_9092 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) * ∏ i, aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_9366 b)) := (aux_lem_20576 h two_ne_zero).aux_sym_9317
  have e := hc ![aux_sym_9366 r + aux_sym_9366 r, 0, 0, 0]
  have aux_sym_8482 : ((2 : ℕ) : ℚ)⁻¹ • (aux_sym_9366 r + aux_sym_9366 r) = aux_sym_9366 r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : aux_sym_4578 Ω (aux_sym_152 (-aux_sym_9366 r)) = aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 r)) := (aux_lem_20576 h two_ne_zero).even _
  have real {m : ℕ} (b : aux_sym_6119 (Fin g) m) : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  have sum (b : aux_sym_6119 (Fin g) 2) : aux_sym_152 (aux_sym_9366 r + aux_sym_9366 r + aux_sym_9366 b) = aux_decl_185 M (up r + up r) + aux_sym_283 b := by
    rw [aux_decl_185, aux_lem_8507, smul_add, ← aux_sym_10726]
    ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]
  have zero : aux_decl_185 (ν := Fin g) 8 0 = 0 := by rw [aux_decl_185, aux_eq_zero_lem_1117, smul_zero]
  choose u s hu k using complex_eq_lem_380 h M₀ hM (up r + up r)
  choose u' t hu' k' using complex_eq_lem_380 h (M := 8) (by decide) (by decide) 0
  simp only [zero, aux_sym_79, aux_eq_zero_lem_719, zero_add, Complex.ofReal_zero, mul_zero, aux_eq_lem_5043, one_mul,
    sum_eq_lem_25 h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, aux_sym_8482, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((aux_lem_26483 (c d + aux_sym_4960 (aux_sym_9366 d) (aux_sym_9366 r + aux_sym_9366 r))).mul ((aux_lem_21206 (aux_lem_7882 d)
    (b := aux_decl_185 M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (aux_lem_26483 (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [aux_sym_1156, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : aux_sym_4578 Ω (aux_decl_185 M (up r + up r) + aux_sym_283 d) =
      ex ((-1 : ℤ) * sym (aux_sym_283 d) (aux_decl_185 M (up r + up r))) * (u d * aux_sym_1156 M Ω (s d)) := by
    rw [← k, aux_sym_79, ← mul_assoc, ← aux_lem_32162]
    simp [aux_eq_lem_5043]
  rw [this]
  ring

end AuxNs4304
