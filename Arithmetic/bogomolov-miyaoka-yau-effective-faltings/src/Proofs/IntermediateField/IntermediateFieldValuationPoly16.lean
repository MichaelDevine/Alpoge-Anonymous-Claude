import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def valuationPolyAlgHomDef_3 (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem alg_hom_ne_zero_of_poly_lem (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem eq_of_poly_lem_249 (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    valuationPolyAlgHomDef_3 b l (p * q) = valuationPolyAlgHomDef_3 b l p + valuationPolyAlgHomDef_3 b l q := by
  unfold valuationPolyAlgHomDef_3
  rw [← sum_eq_lem_128 _ (alg_hom_ne_zero_of_poly_lem l hp) (alg_hom_ne_zero_of_poly_lem l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem aux_eq_zero_lem_565 (l : L) (a : Ω) : valuationPolyAlgHomDef_3 b l (C a) = 0 := by
  simp [valuationPolyAlgHomDef_3, rootMultiplicity_C]

private theorem alg_hom_lt_lem_11 (l : L) (c : Ω) :
    valuationPolyAlgHomDef_3 b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold valuationPolyAlgHomDef_3
  rw [sum_eq_of_finset_lem_29 _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem of_alg_hom_lem_179 {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    aux_decl_898 b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem of_alg_hom_lem_82 {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    aux_decl_898 b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem poly_lem_152 {d : Ω} (h : b d < 1) : aux_decl_898 b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem poly_ne_zero_lem_25 (hK : ValuationPolyMatrixStruct L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : aux_decl_898 b p p') (hp0 : p' ≠ 0) (hu : aux_decl_898 b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, aux_decl_898 b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : aux_sym_10007 b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : aux_sym_10007 b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.aux_sym_6601 u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem ne_zero_of_poly_lem_11 (hK : ValuationPolyMatrixStruct L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : aux_decl_898 b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem eq_of_poly_lem_42 (hb : AuxNs2722 L b) (hK : ValuationPolyMatrixStruct L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : aux_decl_898 b p p') :
    valuationPolyAlgHomDef_3 b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ of_alg_hom_lem_179 ha')
  rw [hC, aux_eq_zero_lem_565, this, rootMultiplicity_C]
  rfl

private theorem poly_ne_zero_lem_8 (hb : AuxNs2722 L b) (hK : ValuationPolyMatrixStruct L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → aux_decl_898 b p p' → p' ≠ 0 →
      valuationPolyAlgHomDef_3 b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => eq_of_poly_lem_42 hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := ne_zero_of_poly_lem_11 hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with h_step_4024
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have h_step_8192 : q.natDegree = n := by
      rw [h_step_4024, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have h_step_4304 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have h_step_27666 : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have h_step_497 : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', aux_sym_2439⟩ := poly_ne_zero_lem_25 hK hpq hp hp0 (of_alg_hom_lem_82 hc') h_step_497
      rw [hpq, eq_of_poly_lem_249 l h_step_27666 h_step_4304, alg_hom_lt_lem_11, ih q q' h_step_8192 hq aux_sym_2439, hpq',
        rootMultiplicity_mul (mul_ne_zero h_step_497 aux_sym_2439), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.aux_eq_lem_8815 h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have aux_sym_1538 : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have aux_sym_8385 : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, aux_sym_8385]; simp only [q₂]; ring
      have h_step_13150 : u ≠ 0 := fun h => h_step_27666 (by rw [aux_sym_8385, h, mul_zero])
      have h_step_19644 : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) h_step_4304
      have h_step_54934 : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), h_step_8192]
      obtain ⟨q', hq, hpq', aux_sym_2439⟩ := poly_ne_zero_lem_25 hK hpu hp hp0 (poly_lem_152 aux_sym_1538) one_ne_zero
      have h_step_54295 : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.aux_le_lem_1249 h)
      have hu : valuationPolyAlgHomDef_3 b     l u = 0 := by
        have h1 : valuationPolyAlgHomDef_3     b l (X - C c) = valuationPolyAlgHomDef_3 b l (C (-c)) + valuationPolyAlgHomDef_3 b l u := by
          rw [aux_sym_8385, eq_of_poly_lem_249 l (by simpa using hc0) h_step_13150]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [h_step_54295]
        rw [alg_hom_lt_lem_11, h2,      aux_eq_zero_lem_565, zero_add] at h1
        exact h1.symm
      rw [hpu, eq_of_poly_lem_249        l h_step_13150 h_step_19644, hu, zero_add, ih q₂ q' h_step_54934 hq aux_sym_2439, hpq', one_mul]

theorem aux_lem_7080 : auxDef_7133 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact poly_ne_zero_lem_8 hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end aux_sym_5167.AuxNs6291.AuxNs6813
