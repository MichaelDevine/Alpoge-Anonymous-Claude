import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.Measure.MeasureMatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex aux_sym_9078.AuxNs6879
variable {g : ℕ}

theorem aux_eq_lem_7025 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℝ) : auxDef_4665 τ y = auxDef_12410 τ (aux_decl_24 y) := by
  unfold auxDef_4665 auxDef_12410 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, aux_eq_lem_4516, aux_decl_24, sub_eq_add_neg, neg_div]

theorem complex_eq_lem_748 (x y : aux_sym_6975 g → ℝ) : (aux_sym_2859.aux_sym_165 (-J (Fin g) ℤ) x y : ℂ) = -aux_sym_165 (J (Fin g) ℤ) (aux_decl_24 x) (aux_decl_24 y) := by
  simp [aux_sym_2859.aux_sym_165, aux_sym_165, dotProduct, mulVec, eq_of_matrix_lem_860, aux_decl_24, -Fintype.sum_sum_type]

theorem aux_eq_lem_8470 (x y : aux_sym_6975 g → ℝ) : aux_decl_24 (x + y) = aux_decl_24 x + aux_decl_24 y := funext fun _ => ofReal_add _ _

theorem aux_lem_30529 (τ : aux_sym_3628 g) (q p : aux_sym_6975 g → ℝ) : aux_sym_2859.aux_sym_1065 (-J (Fin g) ℤ) q (auxDef_4665 τ) p =
    ex (-aux_sym_165 (J (Fin g) ℤ) (aux_decl_24 q) (aux_decl_24 p) / 2) * auxDef_12410 τ (aux_decl_24 p + aux_decl_24 q) := by
  rw [aux_sym_2859.aux_sym_1065, aux_eq_lem_7025, aux_eq_lem_8470, ← complex_eq_lem_748, aux_sym_2859.aux_sym_2758, ex, ofReal_div, ofReal_ofNat]

theorem aux_decl_247 (l1 : AuxNs382) : AuxNs280 := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (aux_eq_lem_7025 τ)]
    exact (aux_lem_23408 h).1.comp (by unfold aux_decl_24; fun_prop)
  have sq : ∀ v, aux_sym_267 (aux_sym_822 τ) *ᵥ aux_sym_267 (aux_sym_822 τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (aux_sym_2859.aux_sym_1914 (-J (Fin g) ℤ) (-aux_sym_822 τ) w : ℂ) = aux_sym_165 (J (Fin g) ℤ) (aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w) (aux_decl_24 w) := by
    rw [aux_sym_2859.aux_sym_1914, complex_eq_lem_748, ← eq_of_matrix_lem_619, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), aux_eq_lem_3684]
    simp
  have e2 : ∀ t : ℂ, aux_decl_24 (aux_sym_2859.aux_sym_13 (-aux_sym_822 τ) t w) = t • ((1 / 2 : ℂ) • aux_decl_24 w + (I / 2) • aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • aux_decl_24 w + (-I / 2) • aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w) := fun t => by
    rw [eq_of_matrix_lem_619, aux_sym_2859.aux_sym_13, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [aux_decl_24] <;> ring
  have aux_sym_7858 : ∀ s : ℂ, AuxNs6879.aux_sym_34 (J (Fin g) ℤ) (auxDef_12410 τ) (s • ((1 / 2 : ℂ) • aux_decl_24 w + (-I / 2) • aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w)) := by
    intro s
    obtain ⟨v, aux_sym_6589⟩ := (aux_iff_lem_276 l1 h (s • ((1 / 2 : ℂ) • aux_decl_24 w + (-I / 2) • aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact aux_sym_6589 ▸ of_complex_lem_658 h.1 v
  generalize aux_sym_267 (aux_sym_822 τ) *ᵥ aux_decl_24 w = v at e1 e2 aux_sym_7858
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-aux_sym_165 (J (Fin g) ℤ) (aux_decl_24 q) ((1 / 2 : ℂ) • aux_decl_24 w + (I / 2) • v) / 2))
    by fun_prop).mul ((aux_lem_23408 h).2 (aux_decl_24 q) ((1 / 2 : ℂ) • aux_decl_24 w + (I / 2) • v)) using 2
  rename_i t
  rw [aux_lem_30529, e2, add_comm _ (aux_decl_24 q), ← add_assoc, aux_sym_7858, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [aux_eq_lem_9143, aux_eq_lem_13934, aux_eq_lem_3684, aux_eq_lem_3091, e1, ← mul_conj']
  have a := aux_lem_30516.aux_lem_290 v v
  have b := aux_lem_30516.aux_lem_290 (aux_decl_24 w) (aux_decl_24 w)
  have c := aux_lem_30516.aux_lem_290 v (aux_decl_24 w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    aux_sym_165 (J (Fin g) ℤ) v (aux_decl_24 w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (aux_lem_30516.aux_lem_290 (aux_decl_24 q) (aux_decl_24 w) - I * aux_lem_30516.aux_lem_290 (aux_decl_24 q) v)

theorem aux_eq_lem_5479 (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← aux_lem_32162, add_halves, aux_lem_5761])

theorem aux_sym_3693 (l1 : AuxNs382) (base : auxDef_369) (d1 : AuxNs280) : auxDef_7556 := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : aux_sym_6975 g → ℚ, auxDef_4665 τ (fun i => (y i : ℝ)) = aux_sym_5344 τ y := fun y => by simp [auxDef_4665, aux_sym_5344]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, aux_sym_2859.aux_sym_165 (-J (Fin g) ℤ) ((-aux_sym_822 τ) *ᵥ x) y = x ⬝ᵥ aux_sym_9137 τ *ᵥ y := fun x y => by
    rw [aux_sym_9137, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, aux_sym_2859.aux_sym_165,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = aux_sym_1372 (-J (Fin g) ℤ) from rfl, map_neg, aux_eq_lem_14722, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (aux_sym_9137 τ)ᵀ = aux_sym_9137 τ from p.1, dotProduct_comm]
  · have : aux_sym_2859.aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_2859.aux_sym_529 a) (auxDef_4665 τ) = aux_sym_4076 a • auxDef_4665 τ := funext fun p => by
      rw [aux_lem_30529, show aux_decl_24 (aux_sym_2859.aux_sym_529 a) = aux_sym_7755 a from funext fun i => ofReal_intCast _, eq_of_complex_lem_205, ← mul_assoc,
        mul_left_comm, ← aux_lem_32162, neg_div, neg_add_cancel, aux_eq_lem_5043, mul_one, Pi.smul_apply, aux_eq_lem_7025, smul_eq_mul]
    rw [this, aux_sym_4076, aux_eq_lem_15892]
    exact (aux_eq_lem_5479 _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [aux_eq_lem_7025, aux_eq_lem_7025, auxDef_12410, auxDef_12410, ← (Equiv.neg _).tsum_eq, show aux_decl_24 (-x) = -aux_decl_24 x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 aux_sym_8380 c hc ((val _).symm.trans (congrFun h0 _))

def aux_decl_176 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem of_complex_lem_569 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-aux_sym_165 (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ aux_sym_7755 k - b ⬝ᵥ a / 2) * aux_decl_176 τ y (aux_sym_7755 k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, aux_decl_176, ← aux_lem_32162, e1, e2, aux_eq_lem_13844, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem complex_lem_100 (τ : aux_sym_3628 g) (x y z w : aux_sym_6975 g → ℂ) (a b c d : Fin g → ℂ) :
    aux_decl_176 τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      aux_decl_176 τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (aux_decl_176 τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      aux_decl_176 τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    aux_decl_176 τ x a * aux_decl_176 τ y b * (aux_decl_176 τ z c * aux_decl_176 τ w d) := by
  simp only [aux_decl_176, ← aux_lem_32162]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem aux_lem_29532 {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def aux_sym_490 (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • aux_sym_7755 (aux_sym_490 c)

theorem sum_eq_zero_lem_3 (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ aux_sym_7755 m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, eq_of_complex_lem_13 (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), aux_eq_lem_5043,
      eq_of_complex_lem_13 (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, aux_eq_lem_4516, aux_sym_490]

theorem aux_decl_328 : AuxNs261 := by
  intro g τ h
  refine ⟨fun c => ex ((aux_sym_490 (c ∘ .inl) ⬝ᵥ aux_sym_490 (c ∘ .inr) : ℤ) / 2), fun c => aux_eq_lem_5479 _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - aux_sym_490 p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, aux_sym_490, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, aux_sym_490, ← forall_and] using h
  have S := norm_of_complex_lem_19 h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((aux_lem_29532 (S (aux_decl_24 x)) (S (aux_decl_24 y)) (S (aux_decl_24 z)) (S (aux_decl_24 w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [aux_eq_lem_7025]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : aux_sym_6975 g → ℝ, aux_decl_24 ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • aux_decl_24 v := fun v => funext fun i => by simp [aux_decl_24]
  have c2 : ∀ u v : aux_sym_6975 g → ℝ, aux_decl_24 (u - v) = aux_decl_24 u - aux_decl_24 v := fun u v => funext fun _ => ofReal_sub _ _
  have aux_sym_10146 : ∀ β p, aux_sym_2859.aux_sym_1065 (-J (Fin g) ℤ) (aux_sym_2859.aux_sym_8482 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (auxDef_4665 τ) p =
      ∑' k, ex (hb β ⬝ᵥ aux_sym_7755 k - hb β ⬝ᵥ hb α / 2) * aux_decl_176 τ (aux_decl_24 p) (aux_sym_7755 k - hb α) := fun β p => by
    rw [aux_lem_30529, show aux_decl_24 (aux_sym_2859.aux_sym_8482 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [aux_decl_24, aux_sym_2859.aux_sym_8482, aux_sym_490, aux_eq_lem_4516, div_eq_inv_mul], auxDef_12410, ← tsum_mul_left]
    simp only [of_complex_lem_569]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ aux_sym_7755 k - hb β ⬝ᵥ hb α / 2) * aux_decl_176 τ y (aux_sym_7755 k - hb α)‖ := fun β y => by
    simp only [← of_complex_lem_569]
    simpa only [norm_mul] using (S _).mul_left _
  have aux_sym_10046 : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((aux_sym_490 β ⬝ᵥ aux_sym_490 α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ aux_sym_7755 a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ aux_sym_7755 b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ aux_sym_7755 c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ aux_sym_7755 d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ aux_sym_7755 (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← aux_eq_lem_15892]
    simp only [← aux_lem_32162, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [aux_sym_10146, c1, c2, aux_eq_lem_8470]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (aux_lem_29532 (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => aux_sym_10046 β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, sum_eq_zero_lem_3 _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => aux_sym_10046 β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (eq_of_complex_lem_13 (b := 0) (aux_sym_490 β ⬝ᵥ a) (by
      simp only [ψ, ← aux_eq_lem_15892, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans aux_eq_lem_5043]
    refine congrArg₂ _ (by simp) ((complex_lem_100 τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end aux_sym_9078.aux_sym_7320
