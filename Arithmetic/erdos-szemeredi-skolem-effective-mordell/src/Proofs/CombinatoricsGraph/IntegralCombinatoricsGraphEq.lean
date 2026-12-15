module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem combinatorics_graph_eq_of_nat_deg_lem_2 {F : Type} [Field F] {n : ℕ} {φ : F[X]} (hφ : φ.natDegree ≤ n)
    (x : F) {y : F} (hy : y ≠ 0) : mvpolyPolyDef_66 n φ x y = y ^ n * φ.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hφ), Finset.mul_sum, mvpolyPolyDef_66]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have deriv_coeff_nat_deg_le_lem_6 : y ^ n = y ^ (n - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [deriv_coeff_nat_deg_le_lem_6, div_pow]
  field_simp

theorem coeff_eq_lem_616 {F : Type} [Field F] (n : ℕ) (φ : F[X]) (x : F) :
    mvpolyPolyDef_66 n φ x 0 = φ.coeff n * x ^ n := by
  rw [mvpolyPolyDef_66, Finset.sum_eq_single n]
  · simp
  · intro i hi core_arithmetic_prop_lem_2620
    have : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this]
  · simp

theorem combinatorics_graph_prop_of_nat_deg_lem_6 {F : Type} [Field F] {n : ℕ} {φ : F[X]} (m : F) (hφ : φ.natDegree ≤ n) :
    DegreeLe (C (C m) * X ^ n - C φ) n := by
  refine ⟨(natDegree_sub_le_of_le (natDegree_C_mul_X_pow_le _ _) (natDegree_C _).le).trans_eq
      (max_eq_left (Nat.zero_le _)),
    fun i => ?_⟩
  rw [coeff_sub, coeff_C_mul_X_pow, coeff_C]
  split_ifs <;> simp [hφ, (natDegree_sub_le _ _).trans]

theorem combinatorics_graph_prop_lem_38 {F : Type} [Field F] {n : ℕ} (φ : F[X]) {m : F} (hm : m ≠ 0) (hn : n ≠ 0) :
    (C (C m) * X ^ n - C φ).IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff r _).mp hr n
  simp only [coeff_sub, coeff_C_mul_X_pow, coeff_C, hn, ↓reduceIte, sub_zero] at h
  exact isUnit_of_dvd_unit h (isUnit_C.mpr hm.isUnit)

theorem combinatorics_graph_eq_lem_1000 : IsWittSubspaceEqPred298 := by
  intro h_step_hyp_59878 h_step_hyp_4338 h_step_hyp_51610 n hn d
  obtain ⟨B, hB⟩ := h_step_hyp_51610 n d
  refine ⟨B + n, fun F _ _ hd φ m hφ hm => ?_⟩
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
  have IsPolyCoeffNatDegLePred6 : φ.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hpos : 0 < φ.natDegree := by rcases hφ.2 with h | h <;> omega
  obtain ⟨K, _, _, t, y, -, hK, hM, -⟩ := h_step_hyp_59878 F n φ m (by omega) hm hφ.1 hpos
  have h_exists_hyp_20 := hB F hd K _ t y hK (h_step_hyp_4338 F K n φ m t y hn hm hφ hK hM) hM (combinatorics_graph_prop_of_nat_deg_lem_6 m IsPolyCoeffNatDegLePred6)
    (combinatorics_graph_prop_lem_38 φ hm core_arithmetic_le_lem_1142)
  set S := {p : F × F | mvpolyPolyDef_66 n φ p.1 p.2 = m} with hS
  have coeff_ne_zero_of_val_lem : (S ∩ {p | p.2 ≠ 0}).encard ≤ B := by
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p : F × F => (p.1 / p.2, 1 / p.2)) ?_ ?_) h_exists_hyp_20
    · rintro ⟨a, b⟩ ⟨hab, hb⟩
      simp only [hS, Set.mem_ofPred_eq, ne_eq] at hab hb ⊢
      rw [combinatorics_graph_eq_of_nat_deg_lem_2 IsPolyCoeffNatDegLePred6 a hb] at hab
      simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_C]
      rw [sub_eq_zero, ← hab, mul_comm, ← mul_assoc, ← mul_pow, one_div_mul_cancel hb, one_pow, one_mul]
    · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
      simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, one_div, inv_inj] at hb hb' h
      obtain ⟨h1, rfl⟩ := h
      rw [div_left_inj' hb] at h1
      rw [h1]
  have witt_subspace_eq_zero_lem_174 : (S ∩ {p | p.2 = 0}).encard ≤ n := by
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
    calc (S ∩ {p | p.2 = 0}).encard ≤ ((P.roots.toFinset : Finset F) : Set F).encard := by
          refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
          · rintro ⟨a, b⟩ ⟨hab, hb⟩
            simp only [hS, Set.mem_ofPred_eq] at hab hb
            subst hb
            rw [coeff_eq_lem_616] at hab
            rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, h_step_hyp_50862]
            simp [hab]
          · rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨a', b'⟩ ⟨-, hb'⟩ h
            simp only [Set.mem_ofPred_eq] at hb hb' h
            simp [h, hb, hb']
      _ = P.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ n := by exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hPdeg)
  calc S.encard ≤ (S ∩ {p | p.2 ≠ 0} ∪ S ∩ {p | p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ (S ∩ {p | p.2 ≠ 0}).encard + (S ∩ {p | p.2 = 0}).encard := Set.encard_union_le _ _
    _ ≤ B + n := add_le_add coeff_ne_zero_of_val_lem witt_subspace_eq_zero_lem_174
    _ = ((B + n : ℕ) : ℕ∞) := by push_cast; rfl

end Corollaries.Integral
