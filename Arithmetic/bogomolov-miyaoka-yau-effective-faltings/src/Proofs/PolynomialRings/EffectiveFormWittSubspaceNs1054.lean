import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial CoreArithmeticNs3662

namespace PolynomialRingsNs1998

def WittSubspaceNs1054 (n : ℕ) (C : ArtinGaloisNs1732) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (matrix_linear_eq_of_mvpoly_poly_lem_274 n y) ∧ (matrix_linear_eq_of_mvpoly_poly_lem_274 n y).totalDegree ≤ n) ∧ aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 n y) = 0

theorem deg_tot_deg_exists_of_mvpoly_poly_lem (pl : IrredMvpolyPolyStruct) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, matrix_linear_eq_of_mvpoly_poly_lem_274 n y = G :=
  ⟨_, pl.combinatorics_graph_eq_lem_462 G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem polynomial_rings_exists_lem_556 (pl : IrredMvpolyPolyStruct) {n : ℕ} {C : ArtinGaloisNs1732} (h : C.PolynomialRingsLemmasNs n) : ∃ y, WittSubspaceNs1054 n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, h_step_hyp_42908, hG'⟩ := pl.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain h_step_hyp_42908 h0).trans hd
  obtain ⟨y, rfl⟩ := deg_tot_deg_exists_of_mvpoly_poly_lem pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem WittSubspaceNs1054.deg_ne_lem {n : ℕ} {C : ArtinGaloisNs1732} {y} (h : WittSubspaceNs1054 n C y) : C.PolynomialRingsLemmasNs n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev polynomialRingsDef_178 (pl : IrredMvpolyPolyStruct) (Γ : ComplexAnalyticNs64) (n : Γ.P → ℕ) : ComplexAnalyticNs64 :=
  Γ.ext (fun π _ => {C : ArtinGaloisNs1732 // C.PolynomialRingsLemmasNs (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => WittSubspaceNs1054 (n π) a.1 y)
    fun _ _ a => polynomial_rings_exists_lem_556 pl a.2

def swap (pl : IrredMvpolyPolyStruct) (Γ : ComplexAnalyticNs64) (n : Γ.P → ℕ) :
    Hom ((polynomialRingsDef_178 pl Γ n).abelian_heights_le_lem_14 fun _ => Fin 2) (polynomialRingsDef_178 pl (Γ.abelian_heights_le_lem_14 fun _ => Fin 2) n) :=
  ⟨fun p => p, ArtinGaloisNs2378.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem sumDef_12 (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (pl : IrredMvpolyPolyStruct) (Γ : ComplexAnalyticNs64) {n : Γ.P → ℕ} (mkPlacedTensor : ArtinGaloisNs2378 n) :
    ConvexMeasureNs1422 (polynomialRingsDef_178 pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, mkPlacedTensor, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.prop_fld_1476 (Γ := Γ.abelian_heights_le_lem_14 fun _ => Fin 2) (Y := fun π _ => {C : ArtinGaloisNs1732 // C.PolynomialRingsLemmasNs (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => WittSubspaceNs1054 (n π) a.1 y) (h := fun _ _ a => polynomial_rings_exists_lem_556 pl a.2)
    (R := fun _ x a => a.1.ArtinGaloisNs2186 x.2) (R' := fun π x y => eval x.2 (matrix_linear_eq_of_mvpoly_poly_lem_274 (n π) y) = 0) ?_ ?_
  · exact PolynomialRingsNs30.pull E (swap pl Γ n)
  · exact IsMatrixLinearExistsPred212.eq (pl.core_arithmetic_eq_lem_20320 (Γ := (Γ.abelian_heights_le_lem_14 fun _ => Fin 2).abelian_heights_le_lem_14 fun _ => ℕ × ℕ) mkPlacedTensor (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.polynomialRingsDef_836 (Γ.abelian_heights_le_lem_14 fun _ => Fin 2) fun _ => ℕ × ℕ))) IsMatrixLinearExistsPred212.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem statement_type_bridge (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (pl : IrredMvpolyPolyStruct) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : ArtinGaloisNs1732} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : ComplexAnalyticNs64) (R) (hR : IsMatrixLinearEqPred170 Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := deg_tot_deg_exists_of_mvpoly_poly_lem pl (le_refl G.totalDegree)
  have N : WittSubspaceNs1054 G.totalDegree C y := by unfold WittSubspaceNs1054; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : WittSubspaceNs1054 G.totalDegree C' y := by unfold WittSubspaceNs1054; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (polynomialRingsDef_178 pl Γ fun _ => G.totalDegree) (Hom.IsPolynomialRingsEqPred1662 Γ _ _ _ _) _
    (sumDef_12 dl IsMatrixLinearExistsPred212 pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨sumDef_200, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.deg_ne_lem⟩⟩ (Sum.elim sumDef_200 y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.deg_ne_lem⟩⟩ (Sum.elim sumDef_200 y) ⟨h0, N'⟩).symm

end PolynomialRingsNs1998

open PolynomialRingsNs1998

theorem polynomial_rings_eq_lem_3492 : IsMatrixLinearEqPred1644 := by
  intro dl IsMatrixLinearExistsPred212 pl
  constructor
  · intro Γ R n mkPlacedTensor hR
    refine PolynomialRingsNs30.congr (dl.prop_fld_1648 (Γ := Γ) (Y := fun π _ => {C : ArtinGaloisNs1732 // C.PolynomialRingsLemmasNs (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => WittSubspaceNs1054 (n π) a.1 y) (h := fun _ _ a => polynomial_rings_exists_lem_556 pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine PolynomialRingsNs30.congr (pl.prop_fld_592 (Γ := Γ.abelian_heights_le_lem_14 fun _ => ℕ × ℕ) mkPlacedTensor (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.polynomial_rings_mem_of_has_deriv_deriv_lem _ h.1
      exact ⟨⟨C, WittSubspaceNs1054.deg_ne_lem ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (polynomialRingsDef_178 pl Γ n) (Hom.IsPolynomialRingsEqPred1662 Γ _ _ _ _) _ (sumDef_12 dl IsMatrixLinearExistsPred212 pl Γ mkPlacedTensor)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.polynomial_rings_mem_of_has_deriv_deriv_lem _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, h_step_hyp_42908, hG'⟩ := pl.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi h_step_hyp_42908
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, statement_type_bridge dl IsMatrixLinearExistsPred212 pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n mkPlacedTensor
    exact ⟨polynomialRingsDef_178 pl (.ArtinGaloisStruct12 P) n, Hom.IsPolynomialRingsEqPred1662 _ _ _ _ _, _, sumDef_12 dl IsMatrixLinearExistsPred212 pl (.ArtinGaloisStruct12 P) mkPlacedTensor, fun π => π, ArtinGaloisNs2378.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end Arithmetic2.EffectiveForm
