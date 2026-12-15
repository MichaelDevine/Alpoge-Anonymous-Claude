import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs734
open PolynomialRingsNs50

theorem polynomial_rings_prop_lem_926 {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : IsCoeffEqZeroPred6 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : CoreArithmeticEchelonNs2 j y) : CoreArithmeticEchelonNs2 j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem mvpoly_poly_prop_lem_234 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : IsMvpolyPolySuppEqZeroPred a b y z F) : IsMvpolyPolySuppEqZeroPred a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem coeff_mem_of_val_lem_6 (cells : ConvexMeasureNs20) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : CoreArithmeticNs2430 L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.CoreArithmeticModelNs) (hN : D'.PolynomialRingsNs74)
    (hdisc : ∀ p ∈ matrixLinearDef_1268 g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have matrixLinearDef_486 := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : CoreArithmeticNs114 g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, matrixLinearDef_486.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      IsCoeffLePred16 (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w h_val_hyp_170
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(matrixLinearDef_486.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ matrixLinearDef_1268 g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast h_val_hyp_170⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.core_arithmetic_eq_lem_24118.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem artin_galois_mem_lem_1010 (cells : ConvexMeasureNs20) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : CoreArithmeticNs2430 O g)
    (D' : CoreArithmeticNs2430 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.CoreArithmeticModelNs) (hiso : (D.map O.subtype).MatrixLinearNs62 D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    CoreArithmeticEchelonNs2 j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      CoreArithmeticEchelonNs2 j (Φ.symm (D'.f j)) := by
  have hmono := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : IsCoeffEqZeroPred6 1 Φ.symm := by
    have := (((cells.core_arithmetic_eq_lem_24118.val_fld_4804 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, polynomial_rings_prop_lem_926 hsymm hmono⟩
  have h_mem_hyp_2002 := hmem
  rw [← hiso.2] at h_mem_hyp_2002
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp h_mem_hyp_2002
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem mvpoly_poly_sum_exists_lem_16 (cells : ConvexMeasureNs20) {L : Type} [Field L] {g : ℕ} (D' : CoreArithmeticNs2430 L g) (hg : 0 < g)
    (hD' : D'.CoreArithmeticModelNs) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, IsMvpolyPolySuppEqZeroPred j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have matrixLinearDef_486 := cells.core_arithmetic_eq_lem_24118.val_fld_5560 L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.core_arithmetic_eq_lem_24118.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (matrixLinearDef_486.2.1 j hj) (matrixLinearDef_486.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, mvpoly_poly_prop_lem_234 Ψ hF⟩

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120.PolynomialRingsNs734
