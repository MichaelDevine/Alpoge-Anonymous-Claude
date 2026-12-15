import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

section
variable {d : ℕ}

private def coreArithmeticDef_48 (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma core_arithmetic_prop_lem_3724 {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    PolynomialRingsNs6 (coreArithmeticDef_48 p q k) ∧ PolynomialRingsNs6 (q :: coreArithmeticDef_48 p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : coreArithmeticDef_48 p q (k + 1) = p :: q :: coreArithmeticDef_48 p q k := by
      simp [coreArithmeticDef_48, List.replicate_succ]
    have h1 : PolynomialRingsNs6 (p :: q :: coreArithmeticDef_48 p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma core_arithmetic_eq_lem_7658 (p q : Fin d) (k : ℕ) :
    abs_sum_exists_of_deg_lem (coreArithmeticDef_48 p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [coreArithmeticDef_48, abs_sum_exists_of_deg_lem]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [coreArithmeticDef_48, abs_sum_exists_of_deg_lem, List.replicate_succ, mul_assoc]

private lemma core_arithmetic_not_lem_24 (submodule_le_lem_172 : DyadicSignedPlaquetteExpansion) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, schemes_curves_mem_lem_272⟩
  have hl := (submodule_le_lem_172 d 1).unique ⟨(core_arithmetic_prop_lem_3724 h k).1, (core_arithmetic_eq_lem_7658 p q k).trans schemes_curves_mem_lem_272⟩
    ⟨List.IsChain.nil, by simp [abs_sum_exists_of_deg_lem]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [coreArithmeticDef_48, List.replicate_succ] at hl

end

theorem core_arithmetic_eq_lem_4698 : IsCoreArithmeticEqPred2922 := by
  intro IsCombinatoricsGraphIffPred16 d V _ _ ε S v p hp q hq hpq hεp h_step_hyp_22564 polynomial_rings_eq_lem_148
  have W := IsCombinatoricsGraphIffPred16.val_fld_4346 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → combinatoricsGraphDef_16 ε v (gen i) = v ∧ derivDef_8 ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [CoreArithmeticNs52.matrix_lt_lem]
  set x : Order.CoreArithmeticNs212 (d + 2) := gen p * gen q with hx
  have hxv : combinatoricsGraphDef_16 ε v x = v ∧ derivDef_8 ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q h_step_hyp_22564).1, (hgen q h_step_hyp_22564).2]
    exact ⟨rfl, rfl⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, combinatoricsGraphDef_16 ε v (x ^ k) = v ∧ derivDef_8 ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ core_arithmetic_prop_lem_12 S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := polynomial_rings_eq_lem_148
  have h_step_hyp_38658 : combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ N) = v := by
    rw [← (W.2.2.2.2 (coreArithmeticDef_36 S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.CoreArithmeticNs212 (d + 2) := fun n => derivDef_8 ε v (coreArithmeticDef_36 S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (coreArithmeticDef_36 S ^ N)).1 _).2, hN1, h_step_hyp_38658, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬MatrixLinearNs2764 ε S v (x ^ k) := fun hoff =>
      ((IsCombinatoricsGraphIffPred16.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [MatrixLinearNs2764, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (deriv_coeff_nat_deg_le_lem_6 k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (core_arithmetic_not_lem_24 IsCombinatoricsGraphIffPred16.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
