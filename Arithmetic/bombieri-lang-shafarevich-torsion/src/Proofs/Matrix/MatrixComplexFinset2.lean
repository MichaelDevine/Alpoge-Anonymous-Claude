import Proofs.Measure.MeasureMatrixSubmodule2
import Proofs.Valuation.ValuationMatrixRingHom
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091
variable {g : ℕ}

theorem of_complex_lem_727 {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem aux_eq_lem_5479 : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem complex_sum_eq_lem_68 (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : aux_sym_6975 g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [eq_of_complex_lem_13 (b := 0) r (by rw [hr]; push_cast; ring), aux_eq_lem_5043]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [eq_of_complex_lem_13 (b := 1 / 2) r (by rw [hr]; push_cast; ring), aux_eq_lem_5479]; norm_num

abbrev aux_sym_7910 (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem of_complex_lem_958 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (a b c d : aux_sym_6975 g → ℂ) :
    HasSum (fun n : aux_sym_7910 g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (auxDef_12410 τ a * auxDef_12410 τ b * auxDef_12410 τ c * auxDef_12410 τ d) :=
  have s := norm_of_complex_lem_19 h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have aux_sym_7098 := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) aux_sym_7098.of_norm).mul (t d) (aux_sym_7098.mul_norm (s d)).of_norm

def E (τ : aux_sym_3628 g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem aux_sym_4782 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {a b c d y : aux_sym_6975 g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (auxDef_12410 τ a * auxDef_12410 τ b * auxDef_12410 τ c * auxDef_12410 τ d) = ∑ m : aux_sym_6975 g → Fin 2, ex (aux_sym_165 (J (Fin g) ℤ) y (aux_sym_7755 (aux_sym_106 m)) / 2) *
      (auxDef_12410 τ (a + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) * auxDef_12410 τ (b + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) *
        auxDef_12410 τ (c + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) * auxDef_12410 τ (d + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m))) := by
  let q : aux_sym_7910 g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have aux_sym_1850 : Function.Involutive fun k : aux_sym_7910 g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : aux_sym_7910 g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((aux_sym_1850.toPerm _).hasSum_iff.2 ((of_complex_lem_958 h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (of_complex_lem_958 h (a + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m))
    (b + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (c + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) (d + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m))).mul_left
      (ex (aux_sym_165 (J (Fin g) ℤ) y (aux_sym_7755 (aux_sym_106 m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (aux_sym_6975 g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (aux_sym_7755 k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((complex_sum_eq_lem_68 (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), aux_sym_7755 k - (x + y ∘ .inr + A α) = aux_sym_7755 (k - r) - x + (aux_sym_7755 r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have aux_sym_7858 : aux_sym_7755 (k - r) - a ∘ .inr + (aux_sym_7755 (l - r) - b ∘ .inr) + (aux_sym_7755 (n - r) - c ∘ .inr) + (aux_sym_7755 (o - r) - d ∘ .inr) +
        (aux_sym_7755 r - y ∘ .inr - A α) + (aux_sym_7755 r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have aux_sym_9368 := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, aux_eq_lem_4516, Pi.zero_apply] at aux_sym_9368 ⊢
      push_cast at x ⊢
      linear_combination x - aux_sym_9368
    have r1 := of_complex_lem_727 aux_sym_7858 (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) aux_sym_7858)
    have r2 := of_complex_lem_727 aux_sym_7858 e1
    have aux_sym_1252 := of_complex_lem_727 e2 e1
    have aux_sym_8663 := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← aux_lem_32162, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at aux_sym_8663 ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - aux_sym_1252 / 2 - aux_sym_8663 / 2
  · have x1 : ∀ x : aux_sym_6975 g → ℂ, (x + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have aux_sym_9368 : ∀ x : aux_sym_6975 g → ℂ, (x + y + (2 : ℂ)⁻¹ • aux_sym_7755 (aux_sym_106 m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have aux_sym_9616 : aux_sym_165 (J (Fin g) ℤ) y (aux_sym_7755 (aux_sym_106 m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [aux_eq_lem_13844, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, aux_eq_lem_4516, aux_sym_106]; ring
    have aux_sym_647 : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (aux_sym_7755 k + aux_sym_7755 l + aux_sym_7755 n + aux_sym_7755 o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, aux_eq_lem_4516, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← aux_lem_32162, F, E, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem eq_of_complex_lem_504 (τ : aux_sym_3628 g) (y : aux_sym_6975 g → ℂ) : auxDef_12410 τ (-y) = auxDef_12410 τ y := by
  rw [auxDef_12410, auxDef_12410, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem aux_eq_lem_7650 (τ : aux_sym_3628 g) (a : AuxStruct24 g) (N : ℚ) : (aux_sym_5344 τ fun i => (a i : ℚ) / N) = auxDef_12410 τ ((N : ℂ)⁻¹ • aux_sym_7755 a) := by
  rw [aux_eq_lem_7111]; congr 1; funext i; simp [aux_eq_lem_4516, div_eq_inv_mul]
theorem aux_eq_lem_1337 (a b : AuxStruct24 g) : aux_sym_165 (J (Fin g) ℤ) (aux_sym_7755 a) (aux_sym_7755 b) = aux_sym_251 a b := by rw [aux_sym_165, eq_of_matrix_lem_315, aux_eq_lem_15892, aux_sym_251]
theorem aux_lem_17960 (τ : aux_sym_3628 g) (a n : AuxStruct24 g) {N : ℤ} (h : N ≠ 0) : (aux_sym_5344 τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (aux_sym_178 n / 2 + aux_sym_251 n a / (2 * N)) * aux_sym_5344 τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [aux_eq_lem_7650, aux_eq_lem_7650, map_add, complex_eq_lem_731, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, eq_of_complex_lem_205, AuxNs6879.aux_sym_4076, aux_eq_lem_15892, aux_eq_lem_3091,
    aux_eq_lem_1337, ← aux_lem_32162]
  congr 2
  congr 1
  field_simp

theorem aux_lem_19106 : auxDef_11178 := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, aux_sym_3191 h τ a = auxDef_12410 τ ((2 * h : ℂ)⁻¹ • aux_sym_7755 a) := fun a => (aux_eq_lem_7650 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : AuxStruct24 g, (2 * h : ℂ)⁻¹ • aux_sym_7755 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • aux_sym_7755 a + (2 : ℂ)⁻¹ • aux_sym_7755 m := fun a m => by
    rw [map_add, complex_eq_lem_731, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [aux_sym_10798, aux_eq_lem_5043], fun a b => by simp only [aux_sym_10798, ← aux_lem_32162]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, eq_of_complex_lem_504], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [aux_sym_10798, ← aux_eq_lem_5479]; congr 1; push_cast; field_simp; norm_num
  · have := aux_lem_17960 τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [aux_sym_3191, this, aux_sym_10798]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [aux_sym_4782 hτ (y := (2 * h : ℂ)⁻¹ • aux_sym_7755 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [aux_eq_lem_3684, aux_eq_lem_1337, aux_sym_10798]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • aux_sym_7755 a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (aux_ne_zero_lem_284 hτ)
    replace hp : auxDef_12410 τ p ≠ 0 := hp
    have aux_sym_5420 := fun p => ((aux_lem_23408 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (aux_sym_5420 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (aux_sym_5420 p) (fun t _ => by
      have := aux_sym_4782 hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, eq_of_complex_lem_504, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end aux_sym_9078.aux_sym_10572
