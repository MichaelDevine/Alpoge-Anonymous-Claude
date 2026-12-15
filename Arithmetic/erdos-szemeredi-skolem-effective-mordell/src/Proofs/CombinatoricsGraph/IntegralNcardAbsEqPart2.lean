module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.IntegralCombinatoricsGraphEq

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private lemma ncard_abs_eq_zero_lem_12 {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (core_arithmetic_le_lem_1142 : n ≠ 0) :
    ({p : F × F | mvpolyPolyDef_66 n φ p.1 p.2 = m} ∩ {p | p.2 = 0}).encard ≤ n := by
  classical
  set P : F[X] := C (φ.coeff n) * X ^ n - C m with h_step_hyp_50862
  have hP : P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff · 0) h
    simp only [h_step_hyp_50862, coeff_sub, coeff_C_mul_X_pow, coeff_C, Ne.symm core_arithmetic_le_lem_1142, ↓reduceIte,
      coeff_zero, zero_sub, neg_eq_zero] at h0
    exact hm h0
  have hPdeg : P.natDegree ≤ n := (natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _)
    (natDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le _))
  calc _ ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
        refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
        · rintro ⟨a, b⟩ ⟨hab, hb⟩
          simp only [Set.mem_ofPred_eq] at hab hb
          subst hb
          rw [coeff_eq_lem_616] at hab
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_step_hyp_50862]
          simp [hab]
        · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
          simp only [Set.mem_ofPred_eq] at hb hb' h
          simp [h, hb, hb']
    _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)

theorem combinatorics_graph_ne_zero_lem_516 : IsWittSubspaceEqPred1584 := by
  intro h_step_hyp_59878 h_step_hyp_4338 G G' hG h_step_hyp_51610 n hn F _ _ φ m hφ hm
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
  have IsPolyCoeffNatDegLePred6 : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := h_step_hyp_59878 F n φ m (by omega) hm hφ.1 hpos
  have h_exists_hyp_20 := h_step_hyp_51610 n F K _ t y hK (h_step_hyp_4338 F K n φ m t y hn hm hφ hK hM) hM (combinatorics_graph_prop_of_nat_deg_lem_6 m IsPolyCoeffNatDegLePred6)
    (combinatorics_graph_prop_lem_38 φ hm core_arithmetic_le_lem_1142)
  set S := {p : F × F | mvpolyPolyDef_66 n φ p.1 p.2 = m} with hS
  set b := n + finrank ℚ F
  have coeff_ne_zero_of_val_lem : (S ∩ {p | p.2 ≠ 0}).encard ≤ G b := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) h_exists_hyp_20
    · rintro ⟨a, c⟩ ⟨hac, hc⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hac hc ⊢
      rw [combinatorics_graph_eq_of_nat_deg_lem_2 IsPolyCoeffNatDegLePred6 a hc] at hac
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hac, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hc, one_pow, one_mul]
    · rintro ⟨a, c⟩ ⟨-, hc⟩ ⟨a', c'⟩ ⟨-, hc'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hc hc' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hc] at h1
      rw [h1]
  obtain ⟨hlt, -, -, hmono, h_step_hyp_16020, -⟩ := core_arithmetic_eq_lem_4820 G hG.1
  have val_fld_2938 : G b ≤ G^[1] b := by rw [Function.iterate_one]
  have hn1 : n ≤ G^[1] b := (Nat.le_add_right n _).trans ((hlt b).le.trans val_fld_2938)
  have hsum : G b + n ≤ G' b :=
    ((h_step_hyp_16020 1 b _ _ val_fld_2938 hn1).1.trans (hmono 2 99 b b (by norm_num) le_rfl)).trans (hG.2 b)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ G b + n := add_le_add coeff_ne_zero_of_val_lem (ncard_abs_eq_zero_lem_12 φ hm core_arithmetic_le_lem_1142)
    _ ≤ G' b := by exact_mod_cast hsum

end Corollaries.Integral
