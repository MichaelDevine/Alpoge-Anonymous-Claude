import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def IsPolyAbsSumNeZeroPred (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem abs_ne_zero_of_poly_lem (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem artin_galois_eq_of_poly_lem_20 (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsPolyAbsSumNeZeroPred b l (p * q) = IsPolyAbsSumNeZeroPred b l p + IsPolyAbsSumNeZeroPred b l q := by
  unfold IsPolyAbsSumNeZeroPred
  rw [← sum_eq_of_abs_lem_4 _ (abs_ne_zero_of_poly_lem l hp) (abs_ne_zero_of_poly_lem l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem artin_galois_eq_zero_lem_216 (l : L) (a : Ω) : IsPolyAbsSumNeZeroPred b l (C a) = 0 := by
  simp [IsPolyAbsSumNeZeroPred, rootMultiplicity_C]

private theorem artin_galois_lt_lem_572 (l : L) (c : Ω) :
    IsPolyAbsSumNeZeroPred b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold IsPolyAbsSumNeZeroPred
  rw [sum_mem_lem_402 _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem artin_galois_prop_lem_2500 {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    IsPrimeExistsPred196 b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem artin_galois_prop_lem_1064 {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    IsPrimeExistsPred196 b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem poly_coeff_abs_exists_lem {d : Ω} (h : b d < 1) : IsPrimeExistsPred196 b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem poly_ne_zero_lem_38 (hK : CoeffStruct8 L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : IsPrimeExistsPred196 b p p') (hp0 : p' ≠ 0) (hu : IsPrimeExistsPred196 b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, IsPrimeExistsPred196 b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : mvpolyPolySuppDef_90 b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : mvpolyPolySuppDef_90 b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.zmod_le_lem_74 u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem artin_galois_ne_zero_of_poly_lem_2 (hK : CoeffStruct8 L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : IsPrimeExistsPred196 b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem artin_galois_eq_of_poly_nat_deg_lem (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : IsPrimeExistsPred196 b p p') :
    IsPolyAbsSumNeZeroPred b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ artin_galois_prop_lem_2500 ha')
  rw [hC, artin_galois_eq_zero_lem_216, this, rootMultiplicity_C]
  rfl

private theorem poly_nat_deg_ne_zero_lem_2 (hb : CoreArithmeticCountNs L b) (hK : CoeffStruct8 L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → IsPrimeExistsPred196 b p p' → p' ≠ 0 →
      IsPolyAbsSumNeZeroPred b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => artin_galois_eq_of_poly_nat_deg_lem hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := artin_galois_ne_zero_of_poly_lem_2 hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with h_step_hyp_4582
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have h_step_hyp_9328 : q.natDegree = n := by
      rw [h_step_hyp_4582, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have h_ne_zero_hyp_142 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have h_step_hyp_31366 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have h_step_hyp_622 : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', polynomial_rings_eq_lem_1442⟩ := poly_ne_zero_lem_38 hK hpq hp hp0 (artin_galois_prop_lem_1064 hc') h_step_hyp_622
      rw [hpq, artin_galois_eq_of_poly_lem_20 l h_step_hyp_31366 h_ne_zero_hyp_142, artin_galois_lt_lem_572, ih q q' h_step_hyp_9328 hq polynomial_rings_eq_lem_1442, hpq',
        rootMultiplicity_mul (mul_ne_zero h_step_hyp_622 polynomial_rings_eq_lem_1442), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.core_arithmetic_le_lem_3692 h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have core_arithmetic_eq_lem_3242 : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have matrixLinearDef_1242 : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, matrixLinearDef_1242]; simp only [q₂]; ring
      have h_ne_zero_hyp_446 : u ≠ 0 := fun h => h_step_hyp_31366 (by rw [matrixLinearDef_1242, h, mul_zero])
      have h_ne_zero_hyp_672 : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) h_ne_zero_hyp_142
      have h_nat_deg_hyp_84 : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), h_step_hyp_9328]
      obtain ⟨q', hq, hpq', polynomial_rings_eq_lem_1442⟩ := poly_ne_zero_lem_38 hK hpu hp hp0 (poly_coeff_abs_exists_lem core_arithmetic_eq_lem_3242) one_ne_zero
      have h_norm_le_hyp_172 : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.core_arithmetic_le_lem_884 h)
      have hu : IsPolyAbsSumNeZeroPred b     l u = 0 := by
        have h1 : IsPolyAbsSumNeZeroPred     b l (X - C c) = IsPolyAbsSumNeZeroPred b l (C (-c)) + IsPolyAbsSumNeZeroPred b l u := by
          rw [matrixLinearDef_1242, artin_galois_eq_of_poly_lem_20 l (by simpa using hc0) h_ne_zero_hyp_446]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [h_norm_le_hyp_172]
        rw [artin_galois_lt_lem_572, h2,      artin_galois_eq_zero_lem_216, zero_add] at h1
        exact h1.symm
      rw [hpu, artin_galois_eq_of_poly_lem_20        l h_ne_zero_hyp_446 h_ne_zero_hyp_672, hu, zero_add, ih q₂ q' h_nat_deg_hyp_84 hq polynomial_rings_eq_lem_1442, hpq', one_mul]

theorem artin_galois_eq_lem_2202 : IsArtinGaloisEqPred1112 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact poly_nat_deg_ne_zero_lem_2 hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
