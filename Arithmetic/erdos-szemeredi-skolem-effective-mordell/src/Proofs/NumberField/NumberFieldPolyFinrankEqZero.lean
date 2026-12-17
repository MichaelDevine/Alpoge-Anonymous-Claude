module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPolyFinsetEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma eq_zero_of_poly_lem_19 {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (aux_sym_1930 : n ≠ 0) :
    ({p : F × F | aux_sym_530 n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
  classical
  set P : F[X] := C (φ.coeff n) * X ^ n - C m with h_step_45036
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff · 0) h
    simp only [h_step_45036, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm aux_sym_1930, ↓reduceIte,
      coeff_zero, zero_sub, neg_eq_zero] at h0
    exact hm h0
  have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
    (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [coeff_eq_of_poly_lem_39] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_step_45036]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem aux_lem_33463 : auxDef_14150 := by
  intro h_step_53000 h_step_3812 G G' hG h_step_45702 n hn F _ _ φ m hφ hm
  have aux_sym_1930 : n ≠ 0 := by omega
  have aux_sym_8921 : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := h_step_53000 F n φ m (by omega) hm hφ.1 hpos
  have h_step_2799 := h_step_45702 n F K _ t y hK (h_step_3812 F K n φ m t y hn hm hφ hK hM) hM (of_poly_lem_266 m aux_sym_8921)
    (of_poly_lem_20 φ hm aux_sym_1930)
  set S := {p : F × F | aux_sym_530 n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have aux_sym_8036 : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) h_step_2799
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [eval_eq_of_poly_lem_12 aux_sym_8921 a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, h_step_14142, -⟩ := aux_lem_6251 G hG.1
  have aux_sym_4939 : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans aux_sym_4939)
  have hsum : G b + n ≤ G' b :=
    ((h_step_14142 1 b _ _ aux_sym_4939 hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add aux_sym_8036 (eq_zero_of_poly_lem_19 φ hm aux_sym_1930)
    _ ≤ G' b := by exact_mod_cast hsum

end AuxNs3019.Integral
