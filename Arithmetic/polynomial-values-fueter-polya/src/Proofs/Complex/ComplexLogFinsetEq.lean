module

public import Proofs.NumberField.NumberFieldPolyMatrix21
public import Proofs.Polynomial.PolyIdealAlgHomEq
public import Proofs.Norm.ComplexNormLogLe2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane ModularForm

theorem aux_eq_lem_2773 : aux_sym_10519 = aux_sym_7873 := rfl

theorem aux_eq_lem_15932 {m : ℕ} (hm : 0 < m) :
    finsetDef_423 m = aux_sym_3002.aux_sym_6642 m := by
  ext x
  rw [aux_sym_3002.aux_iff_lem_551]
  simp only [finsetDef_423, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem aux_sym_2791 {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (aux_sym_2202 : ∀ x ∈ finsetDef_423 m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ aux_sym_3002.aux_sym_6642 m, pt x = aux_sym_3002.aux_sym_5569 x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [aux_sym_3002.complex_eq_lem_47 hx, aux_sym_2202 x (by rwa [aux_eq_lem_15932 hm])]

theorem aux_lem_33037 : polyZmodPrimeDef_2 := by
  intro l hl
  refine ⟨aux_sym_3002.polyFinsetCardDef_5 l,
    aux_sym_3002.poly_eq_of_prime_lem_2 hl,
    aux_sym_3002.eq_of_prime_lem_70 hl,
    aux_sym_3002.zmod_eq_of_prime_lem_10 hl, ?_⟩
  intro τ pt aux_sym_2202
  rw [aux_eq_lem_15932 hl.pos, aux_eq_lem_2773, aux_sym_3002.aux_sym_2636]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [aux_sym_2791 hl.pos aux_sym_2202 x hx]

theorem aux_lem_13567 : polyComplexEvalDef_6 := by
  intro m hm hsq
  refine ⟨aux_sym_3002.polyFinsetCardDef_5 m,
    aux_sym_3002.aux_lem_11962 hm hsq, ?_⟩
  intro τ pt aux_sym_2202
  rw [aux_eq_lem_15932 hm, aux_eq_lem_2773, aux_sym_3002.aux_sym_2636]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [aux_sym_2791 hm aux_sym_2202 x hx]

theorem aux_lem_16622 : matrixDetComplexDef_44 :=
  fun A hA τ hτ ↦ aux_sym_3002.aux_sym_9935 A hA τ hτ

theorem aux_lem_14070 : complexLogSumDef_2 := by
  intro m hm τ hτ hτ2 pt aux_sym_2202
  rw [aux_eq_lem_15932 hm]
  calc ∑ x ∈ aux_sym_3002.aux_sym_6642 m, AuxNs3019.iSupDef_5 (pt x)
      = ∑ x ∈ aux_sym_3002.aux_sym_6642 m,
          aux_sym_3002.iSupDef_5 (aux_sym_3002.aux_sym_5569 x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [aux_sym_2791 hm aux_sym_2202 x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        aux_sym_3002.log_sum_le_lem_2 hm hτ hτ2

end AuxNs3019
