import Proofs.NumberField.NumberFieldPlacePoly3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem aux_sym_6595 : polyFinrankSubmoduleDef → polyCardDef_3 → aux_sym_3065 := by
  intro aux_sym_6912 aux_sym_6340 L _ m O₁ O₂ aux_sym_995 c₁ c₂ aux_sym_8921 h
  have aux_sym_2220 := fun G : L[X][X] => aux_sym_6912 L m m 0 0 G 0
  have c₁' := (aux_sym_2220 O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], AuxNs699 m O → ∀ x y, x ∈ aux_sym_8060 (swap O) y ↔ y ∈ aux_sym_8060 O x := fun O c x y => by
    rw [(aux_sym_6340 L m _ y ((aux_sym_2220 O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (aux_sym_6340 L m _ x c).2.2, ← (aux_sym_2220 O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := polyDef_208 O₁ * aux_decl_550 O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ aux_sym_995, ∑ y ∈ aux_sym_8060 O₁ v, if x' ∈ aux_sym_8060 (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ aux_sym_995, ∀ y ∈ aux_sym_8060 O₁ v, (aux_sym_995.filter fun x' => x' ∈ aux_sym_8060 (swap O₂) y) = aux_sym_8060 (swap O₂) y := by
    intro v aux_sym_6589 y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v aux_sym_6589).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ aux_sym_995, c x' = ∑ h_step_54985 ∈ aux_sym_995, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v aux_sym_6589 => ?_
    rw [sum_comm, hn, ← (h v aux_sym_6589).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v aux_sym_6589 y hy, (h v aux_sym_6589).1.2 y hy]
  have le : ∀ x' ∈ aux_sym_995, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ aux_sym_995, ∑ y ∈ aux_sym_8060 O₂ x', if v ∈ aux_sym_8060 (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ aux_sym_8060 O₂ x', aux_decl_550 O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (aux_sym_2220 O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v aux_sym_6589 => (mem_filter.1 aux_sym_6589).2).trans (aux_sym_6340 L m _ y c₁').2.1
      _ ≤ aux_decl_550 O₁ * polyDef_208 O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (aux_sym_6340 L m _ x' c₂).2.1
      _ ≤ n := aux_sym_8921
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold aux_sym_4184
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ aux_sym_995, (n : L) * v = ∑ x' ∈ aux_sym_995, ∑ v ∈ aux_sym_995, ∑ y ∈ aux_sym_8060 O₁ v, if x' ∈ aux_sym_8060 (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v aux_sym_6589 => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v aux_sym_6589 y hy]

theorem aux_sym_8197 : AuxNs301 := by
  intro L _ _ O₁ O₂ aux_sym_995 aux_sym_8036 h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, aux_sym_6589, hmax⟩ := exists_max_image aux_sym_995 (fun v => Complex.normSq (φ v)) aux_sym_8036
  refine ⟨v, aux_sym_6589, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v aux_sym_6589
  have e : ∑ y ∈ aux_sym_8060 O₁ v, ∑ x' ∈ aux_sym_8060 (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ aux_sym_8060 O₁ v, ∑ x' ∈ aux_sym_8060 (swap O₂) y, (v - x') = (aux_decl_550 O₂ : L) * v - ∑ x' ∈ aux_sym_8060 (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, aux_sym_4184, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ aux_sym_995, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ aux_sym_8060 O₁ v, ∀ x' ∈ aux_sym_8060 (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end AuxNs604.AuxStruct23
