import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_eq_lem_4262 (aux_sym_5944 : auxDef_9554) {y : F} (hy : y ≠ 0) (P : aux_sym_9762 k F) :
    auxDef_12060 k y P = max 0 (-(P.aux_sym_61 y)) := by
  unfold auxDef_12060
  refine AuxNs84.aux_eq_lem_7444 _ ((aux_sym_5944 k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [AuxNs699 k F] in
private theorem lin_indep_lem_55 {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem aux_lem_26028 : auxDef_10834 := by
  intro hN hI hF hS hM _ _ _ aux_sym_5944 _ k F _ _ _ _ x hx
  obtain ⟨aux_sym_6778, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : AuxNs84 k F := ∑ i, auxDef_12060 k (u i : F)
  have h_step_5293 : ∀ (P : aux_sym_9762 k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.aux_sym_61 (u i))) ≤ C P := by
    intro P i
    rw [← aux_eq_lem_4262 aux_sym_5944 (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => auxDef_12060 k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [aux_eq_lem_4262 aux_sym_5944 (hu0 i') P]
    exact le_max_left _ _
  have aux_sym_9176 : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [aux_eq_lem_4262 aux_sym_5944 (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (h_step_5293 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.aux_sym_377, fun r => ?_⟩
  set A := (r : ℤ) • auxDef_12060 k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ aux_sym_2217 k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.aux_lem_108 hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [aux_eq_lem_4262 aux_sym_5944 hx0 P]
    have hc := h_step_5293 P i
    have hui := le_max_right 0 (-(P.aux_sym_61 (u i)))
    rcases le_total 0 (P.aux_sym_61 x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := aux_sym_2217 k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have aux_sym_5406 : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (lin_indep_lem_55 aux_sym_6778).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have aux_sym_8200 := linearIndependent_smul aux_sym_5406 u.linearIndependent
  have aux_sym_6589 : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert aux_sym_8200 using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := aux_sym_6589.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have aux_sym_5024 := hS k F A (A + C) (le_add_of_nonneg_right aux_sym_9176)
  rw [add_sub_cancel_left] at aux_sym_5024
  have h_step_24792 : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at h_step_24792
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end aux_sym_5167.AuxNs6291
