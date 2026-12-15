module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs58CardEq342
public import Proofs.MatrixLinear.CoreArithmeticNs58MatrixLinear764
public import Proofs.CombinatoricsGraph.CoreArithmeticNs58CombinatoricsGraph578
public import Proofs.PolynomialRings.CoreArithmeticNs58Mono

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_eq_lem_274 (g : ℕ) : Fintype.card (matrixDef_580 g) = finrankDef_26 g := by
  rw [finrankDef_26, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def mvpolyPolySuppDef_92 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem coeff_eq_of_mvpoly_poly_lem_148 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (mvpolyPolySuppDef_92 c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [mvpolyPolySuppDef_92, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_946 {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (mvpolyPolySuppDef_92 c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvpolyPolySuppDef_92, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem tot_deg_le_of_mvpoly_poly_lem_130 {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem polynomial_rings_prop_of_matrix_lem_20 (hM : 0 < M) {k H E C δ : ℕ} (h_mem_hyp_1406 : PolynomialRingsNs1810 g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : combinatoricsGraphDef_64 g)
    (V : ZmodStruct58 g M → combinatoricsGraphDef_64 g) (hU : U ∈ IsAbsMemPred30 g M)
    (h_step_hyp_15848 : ∀ x : absDef_104 g, U.1 x = x.1 none ^ k * u (matrixDef_182 x.1))
    (hV : ∀ Γ : MatrixLinearNs1210 g M, Γ.matrixLinearDef_40 (V Γ.zmodDef_376) = (δ : ℂ) • U)
    (h_step_hyp_44962 : ∀ κ, CombinatoricsGraphNs478 M k H E (V κ)) : PolynomialRingsNs1654 (polynomialRingsDef_208 g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (matrixDef_580 g)) → combinatoricsGraphDef_64 g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => matrixSumMatrixDef_10 M (f i)
  let Y : ZmodStruct58 g M → Option (Option (matrixDef_580 g)) → combinatoricsGraphDef_64 g :=
    fun κ o => Option.elim o (V κ) fun i => matrixLinearDef_764 κ (f i)
  let w : Option (Option (matrixDef_580 g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (matrixDef_580 g))) = finrankDef_26 g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_eq_lem_274]
  have hX : ∀ o, X o ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, WittSubspaceNs1122.smul ⟨u, h_step_hyp_15848⟩ _⟩
      change (δ : ℂ) • U ∈ IsAbsMemPred30 g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨matrix_linear_mem_lem_1004 M (f i), matrix_linear_eq_lem_3666 M (f i)⟩
  have hY : ∀ (Γ : MatrixLinearNs1210 g M) o, Γ.matrixLinearDef_40 (Y Γ.zmodDef_376 o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact matrix_linear_eq_lem_6520 hM Γ (f i)
  have h_step_hyp_52186 : ∀ κ o, CombinatoricsGraphNs478 M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact h_step_hyp_44962 κ
    · exact ((combinatorics_graph_eq_lem_1360 hM (κ.1 (f i))).mono hH (Nat.zero_le E)).combinatorics_graph_prop_lem_1390 hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, h_sum_hyp_22, h_eq_hyp_7576⟩ := combinatorics_graph_prop_of_card_lem_4 hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY h_step_hyp_52186 h_mem_hyp_1406
  rw [hcard] at hPdeg h_sum_hyp_22
  have h_ne_zero_hyp_66 : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (mvpolyPolySuppDef_92 (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_eq_of_mvpoly_poly_lem_148] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨mvpolyPolySuppDef_92 (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [coeff_eq_of_mvpoly_poly_lem_148] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ h_ne_zero_hyp_66))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (mvpolyPolySuppDef_92 (δ : ℤ) P).support, ((mvpolyPolySuppDef_92 (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((mvpolyPolySuppDef_92 (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [coeff_eq_of_mvpoly_poly_lem_148, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ polynomialRingsDef_290 g M (finrankDef_26 g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((tot_deg_le_of_mvpoly_poly_lem_130 ha none).trans hPdeg))
      _ = δ ^ polynomialRingsDef_290 g M (finrankDef_26 g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ polynomialRingsDef_290 g M (finrankDef_26 g + 2) k C * polynomialRingsDef_920 g M (finrankDef_26 g + 2) k H E C :=
          Nat.mul_le_mul_left _ h_sum_hyp_22
      _ ≤ polynomialRingsDef_208 g M k H E C δ := by
          rw [polynomialRingsDef_208, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, h_step_hyp_61810, h_norm_le_hyp_88⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ μ
    have zmodDef_48 : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x).restrictScalars ℤ) P
      rw [h_eq_hyp_7576, map_zero] at h
      exact h.symm
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_946]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans zmodDef_48
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [h_step_hyp_15848, h_step_hyp_61810, h_norm_le_hyp_88, Int.cast_natCast]
    · change μ * matrixDef_668 M τ (f i) = (matrixSumMatrixDef_10 M (f i)).1 x
      rw [combinatorics_graph_eq_lem_210, h_step_hyp_61810, h_norm_le_hyp_88]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
