import Proofs.General.AuxModule57
import Proofs.NumberField.NumberFieldMatrixLinearMapEq
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.Matrix.MatrixMod15

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : aux_sym_9092 n → k} {a a' b b' : aux_sym_9092 n}
open aux_sym_1701.MvpolyMatrixNs4

theorem aux_eq_lem_2046 (E : ℚ → k) {β : aux_sym_9092 n} (h : 4 • β ∈ AuxStruct291 n) : ∃ (i : aux_sym_6119 n 4) (t : ℚ),
    ∀ θ, AuxNs5024 2 E θ → ∀ A, T E θ A β = E t * T E θ A (aux_sym_9366 i) := by
  obtain ⟨z, hz⟩ := aux_iff_lem_550.1 h
  obtain ⟨i, hl, -⟩ := aux_lem_30983 four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = aux_sym_9366 i + l := ⟨β - aux_sym_9366 i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + aux_sym_4960 (aux_sym_9366 i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.aux_sym_5201 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [aux_eq_lem_9959, map_add, LinearMap.add_apply, aux_eq_lem_6906 l A]
  congr 2
  ring

theorem aux_mem_lem_2524 {β : aux_sym_9092 n} (h : 2 • β ∈ AuxStruct291 n) : 4 • β ∈ AuxStruct291 n := aux_lem_23187 h

theorem aux_eq_lem_12776 (h : AuxNs5024 2 E θ) (h' : AuxNs5024 2 E θ') {c : k} (p : aux_sym_10744 4 E θ a = c • aux_sym_10744 4 E θ' a')
    {β : aux_sym_9092 n} (m : 4 • β ∈ AuxStruct291 n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := aux_eq_lem_2046 E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (aux_sym_9366 i) = c * T E θ' (4 • a') (aux_sym_9366 i) from congrFun p i]
  ring

theorem aux_lem_30168 (d : aux_sym_2073 a) (d' : aux_sym_2073 b) : aux_sym_2073 (a + b) ∧ aux_sym_2073 (a - b) ∧ aux_sym_2073 (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ AuxStruct291 n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ AuxStruct291 n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem aux_ne_zero_lem_458 (h : AuxNs5024 2 E θ) (s : aux_sym_5458 θ) (d : aux_sym_2073 a) : ∃ i, aux_sym_10744 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (aux_lem_30168 d d).2.2
  obtain ⟨i, t, e⟩ := aux_eq_lem_2046 E (aux_mem_lem_2524 b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (aux_ne_zero_lem_626 h _) b₂))⟩

theorem aux_sym_4782 (E : ℚ → k) (β : Fin 4 → aux_sym_9092 n) (h₁ : ∀ j, 4 • β j ∈ AuxStruct291 n) (h₂ : 2 • ∑ j, β j ∈ AuxStruct291 n) :
    ∃ (κ : aux_sym_6119 n 2 → k) (ι : aux_sym_6119 n 2 → Fin 4 → aux_sym_6119 n 4), ∀ θ, aux_sym_4644 E θ → ∀ (A : Fin 4 → aux_sym_9092 n) (B : aux_sym_9092 n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (aux_sym_9366 (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : aux_sym_6119 n 2) j => aux_eq_lem_2046 E (β := β j - δ + aux_sym_9366 b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (aux_mem_lem_2524 (aux_mem_lem_1292 two_ne_zero b)))
  refine ⟨fun b => E (-aux_sym_4960 (aux_sym_9366 b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.aux_sym_2332
  have s1 : ∀ (A : Fin 4 → aux_sym_9092 n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.aux_sym_9317 fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have aux_sym_7858 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at aux_sym_7858
  simp only [← add_assoc, add_sub_assoc'] at aux_sym_7858 ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← aux_sym_7858]
  have aux_sym_755 : ∑ j, aux_sym_4960 (β j) (A j) + aux_sym_4960 (aux_sym_9366 b) (-(2 • (B + δ))) =
      -aux_sym_4960 (aux_sym_9366 b) (2 • δ) + ∑ j, aux_sym_4960 (β j - δ + aux_sym_9366 b) (A j - B) := by
    simp only [aux_eq_lem_9959, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [aux_sym_9832 h, aux_sym_9832 h, ← mul_assoc, ← h.add, aux_sym_755, h.add]
  ring

variable (h : aux_sym_4644 E θ) (h' : aux_sym_4644 E θ') (t : (2 : k) ≠ 0) (s : aux_sym_5458 θ) (s' : aux_sym_5458 θ') (o : aux_sym_7730 E θ θ' 0 0)
include h h'

theorem aux_sym_7730.aux_sym_191 (p : aux_sym_7730 E θ θ' a a') : aux_sym_7730 E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (aux_sym_9366 i) = c * T E θ' (4 • -a') (aux_sym_9366 i)
  rw [smul_neg, smul_neg, ← neg_neg (aux_sym_9366 i), aux_eq_lem_11060 h.aux_sym_2332, aux_eq_lem_11060 h'.aux_sym_2332]
  exact aux_eq_lem_12776 h.aux_sym_2332 h'.aux_sym_2332 p (smul_neg 4 (aux_sym_9366 i) ▸ neg_mem (aux_mem_lem_1292 four_ne_zero i))

theorem aux_sym_7730.aux_sym_5201 (p : aux_sym_7730 E θ θ' a a') (l : b - a ∈ AuxStruct291 n) (l' : b' - a' ∈ AuxStruct291 n) : aux_sym_7730 E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := aux_eq_lem_5335 h.aux_sym_2332 a l
  have e' := aux_eq_lem_5335 h'.aux_sym_2332 a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (aux_ne_zero_lem_626 h.aux_sym_2332 _) c₀) (inv_ne_zero (aux_ne_zero_lem_626 h.aux_sym_2332 _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (aux_ne_zero_lem_626 h.aux_sym_2332 _) _).symm⟩

include t s s' o

theorem aux_sym_7730.add (d : aux_sym_2073 a) (d' : aux_sym_2073 b) (p : aux_sym_7730 E θ θ' a a') (q : aux_sym_7730 E θ θ' b b') :
    aux_sym_7730 E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.aux_sym_191 h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.aux_sym_191 h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := aux_ne_zero_lem_458 h.aux_sym_2332 s (aux_lem_30168 d d').2.1
  obtain ⟨i₀, hi⟩ := aux_ne_zero_lem_458 h.aux_sym_2332 s (aux_lem_30168 d d').1
  have m := fun i : aux_sym_6119 n 4 => aux_mem_lem_1292 four_ne_zero i
  have key : ∀ i, aux_sym_10744 4 E θ (a + b) i * (c₀ ^ 2 * aux_sym_10744 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * aux_sym_10744 4 E θ' (a' - b') j * aux_sym_10744 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have h_step_36659 : 4 • -(aux_sym_9366 i + aux_sym_9366 j) ∈ AuxStruct291 n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(aux_sym_9366 i + aux_sym_9366 j)) ⟨2, h_step_36659⟩
    rw [zero_add] at x₂
    have my : 4 • (-(aux_sym_9366 i + aux_sym_9366 j) + y) ∈ AuxStruct291 n := smul_add 4 _ y ▸ add_mem h_step_36659 (aux_mem_lem_2524 y₁)
    obtain ⟨κ, ι, H⟩ := aux_sym_4782 E ![aux_sym_9366 i, aux_sym_9366 j, -(aux_sym_9366 i + aux_sym_9366 j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, aux_mem_lem_2524 x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, aux_sym_4644 E θ → ∀ a b : aux_sym_9092 n, 2 ^ Fintype.card n * (aux_sym_10744 4 E θ (a + b) i *
        aux_sym_10744 4 E θ (a - b) j * T E θ (4 • 0) (-(aux_sym_9366 i + aux_sym_9366 j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (aux_sym_10744 4 E θ b (ι l 0) * aux_sym_10744 4 E θ (-b) (ι l 1) * aux_sym_10744 4 E θ (-a) (ι l 2) *
          aux_sym_10744 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : aux_sym_9092 n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := aux_eq_lem_12776 h.aux_sym_2332 h'.aux_sym_2332 p₀ my
    have z₂ := aux_eq_lem_12776 h.aux_sym_2332 h'.aux_sym_2332 p₀ (aux_mem_lem_2524 x₁)
    have w₁ : T E θ' (4 • 0) (-(aux_sym_9366 i + aux_sym_9366 j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, aux_lem_70 h.aux_sym_2332]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, aux_lem_70 h.aux_sym_2332]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * aux_sym_10744 4 E θ' (a' - b') j / (c₀ ^ 2 * aux_sym_10744 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end aux_sym_4240.K

end
