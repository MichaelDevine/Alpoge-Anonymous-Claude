import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_14976 : auxDef_9737 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 aux_sym_4595 f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_3452 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨aux_sym_10825, aux_sym_4746, G2⟩, -⟩ := T.aux_sym_10060 L Ω F t₀ hB X b S M hM
  have aux_sym_6713 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => aux_sym_10825.ne γ (by simp [h])
  obtain ⟨aux_sym_8878, -, aux_sym_2249⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ aux_sym_10825).1 j
  let p : S.aux_sym_10325 → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.AuxStruct4 γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.AuxStruct4 γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, aux_sym_6589, e⟩ := hf γ
    have := pow_ne_zero (k + j) (aux_sym_6713 γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (aux_sym_6713 γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.aux_sym_2786 γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.aux_decl_114
    · have : ∀ w, w * M.gen X (S.aux_sym_2786 γ) ^ (k + j) ∈ M.AuxStruct4 (S.aux_sym_2786 γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.AuxStruct4 γ := fun w => by
        rw [(T.loc.fld_450 L Ω F t₀ hB X b S M hM γ h).1, M.aux_lem_29337, neg_pow, ← M.aux_lem_23645 hC, ← M.aux_lem_23645 hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.aux_iff_lem_272.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using aux_sym_10825.size i P P'
  obtain ⟨φ, hφ⟩ := T.aux_sym_2895 L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} aux_sym_8878
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(aux_sym_2249 i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(aux_sym_2249 i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.aux_lem_29640 hC.fld_2430 i).nonempty
      obtain ⟨u, hu, v, aux_sym_6589, e⟩ := aux_sym_4595 ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.AuxStruct4 ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ aux_sym_8878).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := aux_sym_6713 ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (aux_sym_5404 - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.aux_le_lem_7799 (hM.aux_le_lem_6363 hu.2.1 (hM.aux_le_lem_7799 (mv _ _ a2) (mv _ _ aux_sym_6691)))
        (hM.aux_le_lem_6363 aux_sym_6589.2.1 (hM.aux_le_lem_7799 (mv _ _ a1) (mv _ _ aux_sym_8407)))))
    (((hC.fld_2726 Ω F s s0).union aux_sym_10825.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.aux_sym_9276 x)
      have a2 := x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1014 hC.aux_sym_7194 a1 (x.aux_lem_14900 hC (.inr h.2.ge) (k + j)))
        (x.aux_lem_32867 hC s0 h.1)
      have := aux_sym_6713 (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (aux_sym_3452 _ _).mpr fun γ => ?_, s * φ, (aux_sym_3452 _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.aux_lem_23645 hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((aux_sym_3452 _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.aux_lem_23645 hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((aux_sym_3452 _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end aux_sym_5167.AuxNs6225.Loc
