module
public import Proofs.Polynomial.PolyPrimeComplex
public import Proofs.NumberField.NumberFieldValuationPolyEq4

@[expose] public section

namespace AuxNs482

open NumberField IsDedekindDomain Module aux_sym_4157 AuxNs3019 Polynomial

def auxDef_14141 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem aux_le_lem_907 {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    auxDef_14141 c d ≤ auxDef_14141 c' d := by
  unfold auxDef_14141
  have := h d
  omega

theorem computable_lem_108 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (auxDef_14141 c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem aux_eq_lem_11017 {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem aux_eq_lem_1362 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (aux_sym_6589 : v ∉ finsetDef_122 x) : v.valuation F x = 1 := by
  by_contra h
  exact aux_sym_6589 ((aux_iff_lem_416 hx).mpr h)

theorem aux_lem_31642 {c : ℕ → ℕ} (hc : auxDef_13851 c) :
    auxDef_7412 (auxDef_14141 c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [auxDef_14141, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with h_step_39304
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have aux_sym_8036 : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have aux_sym_8050 : α₁ - α₂ ≠ 0 := aux_sym_8036 hx₁ hx₂ h12
  have h_step_5417 : α₁ - α₃ ≠ 0 := aux_sym_8036 hx₁ hx₃ h13
  have h_step_24309 : α₂ - α₃ ≠ 0 := aux_sym_8036 hx₂ hx₃ h23
  have h_step_22049 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have h_step_45385 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have h_step_42418 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ finsetDef_122 (e₁ - e₂) ∪ finsetDef_122 (e₁ - e₃) ∪ finsetDef_122 (e₂ - e₃) with h_step_53689
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v aux_sym_6589
    simp only [h_step_53689, Finset.mem_union, not_or] at aux_sym_6589
    obtain ⟨⟨⟨h_step_36671, h_step_30348⟩, h_step_46759⟩, h_step_21273⟩ := aux_sym_6589
    refine ⟨?_, ?_, ?_⟩
    · refine aux_eq_lem_11017 (hα₁ v h_step_36671) (hα₂ v h_step_36671)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, aux_eq_lem_1362 h_step_22049 h_step_30348]
    · refine aux_eq_lem_11017 (hα₁ v h_step_36671) (hα₃ v h_step_36671)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, aux_eq_lem_1362 h_step_45385 h_step_46759]
    · refine aux_eq_lem_11017 (hα₂ v h_step_36671) (hα₃ v h_step_36671)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, aux_eq_lem_1362 h_step_42418 h_step_21273]
  have aux_sym_8671 : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have aux_sym_7506 : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with h_step_24134
  set w := (α₂ - α₃) / (α₁ - α₃) with h_step_1823
  have hu : AuxNs3809 T u := by
    refine ⟨div_ne_zero aux_sym_8050 h_step_5417, fun v aux_sym_6589 => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v aux_sym_6589
    rw [h_step_24134, map_div₀, h1, h2, div_one]
  have hw : AuxNs3809 T w := by
    refine ⟨div_ne_zero h_step_24309 h_step_5417, fun v aux_sym_6589 => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v aux_sym_6589
    rw [h_step_1823, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [h_step_24134, h_step_1823, one_mul, one_mul, ← add_div, div_eq_one_iff_eq h_step_5417]; ring
  have h_step_14237 := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [aux_sym_7452, add_zero] at h_step_14237
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have aux_sym_1386 : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← aux_sym_8671, h_step_24134]; field_simp
  have h_step_50472 : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [h_step_1823]; field_simp
  have h_step_36178 : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, h_step_50472, aux_sym_1386, ← aux_sym_7506]; ring
  have h_step_15154 : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← aux_sym_7506]; field_simp; ring
  have h_step_2897 : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with h_step_26333
  have L2 : ht (2 : F) = Real.log 2 := by
    have := log_lem_44 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have h_step_14704 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_9303 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := log_le_lem_657 e₂ e₁
  have h31 := log_le_lem_657 e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (log_le_lem_657 _ _).trans (by linarith [aux_le_lem_9477 (e₂ - e₁) u])
  have h_step_44778 : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := log_le_lem_657 (1 : F) u; rw [aux_sym_7452] at this; linarith
  have aux_sym_1270 : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := aux_eq_lem_12976 t 2
    rw [h_step_36178] at h
    have := aux_le_lem_9477 ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [h_step_15154]
    have a1 := aux_le_lem_9477 (t + (e₃ - e₁) / t) 2
    have a2 := aux_le_lem_992 t ((e₃ - e₁) / t)
    have a3 := aux_le_lem_9477 (e₃ - e₁) t
    linarith
  have h_step_55359 : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [h_step_2897]
    have aux_sym_8407 := aux_le_lem_992 (α₁ ^ 2) e₁
    have aux_sym_6691 := aux_eq_lem_12976 α₁ 2
    push_cast at aux_sym_6691
    linarith
  have hT : aux_decl_841 T ≤ aux_decl_841 S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have aux_sym_5336 := le_of_finset_lem_10 (S ∪ finsetDef_122 (e₁ - e₂) ∪ finsetDef_122 (e₁ - e₃))
      (finsetDef_122 (e₂ - e₃))
    have aux_sym_5555 := le_of_finset_lem_10 (S ∪ finsetDef_122 (e₁ - e₂)) (finsetDef_122 (e₁ - e₃))
    have aux_sym_3657 := le_of_finset_lem_10 S (finsetDef_122 (e₁ - e₂))
    have p1 := aux_sym_8866 (e₁ - e₂)
    have p2 := aux_sym_8866 (e₁ - e₃)
    have aux_sym_838 := aux_sym_8866 (e₂ - e₃)
    rw [h_step_53689]
    linarith
  have h_step_38535 := log_le_lem_657 e₁ e₂
  have h_step_14754 := log_le_lem_657 e₁ e₃
  have h_step_41318 := log_le_lem_657 e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := aux_sym_6339 e₁
  have aux_sym_6544 := aux_sym_6339 e₂
  have aux_sym_1186 := aux_sym_6339 e₃
  have aux_sym_3125 := le_of_finset_lem_129 S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + aux_decl_841 S with hX
  have aux_sym_4786 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + aux_decl_841 T :=
    by linarith [le_of_finset_lem_129 T]
  have h_step_1003 : 1 + Real.log |(discr F : ℝ)| + aux_decl_841 T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := h_step_14237.trans (mul_le_mul_of_nonneg_left h_step_1003 hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end AuxNs482
