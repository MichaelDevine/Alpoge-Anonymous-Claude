module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.ArtinGalois.ArtinGaloisNs1834ArtinGaloisStruct160
public import Proofs.PolynomialRings.PolynomialRingsNs2126Eq96
public import Proofs.MatrixLinear.DualMatrixLinearEqPart2
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.PolynomialRings.PolynomialRingsNs2126Iff260
public import Proofs.ArtinGalois.ArtinGaloisNs1834ArtinGaloisInj
public import Proofs.CoreArithmetic.ArtinGaloisNs1834Eq96

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal

namespace ArtinGaloisNs1834

theorem artin_galois_prop_lem_2920 {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Φ]
    [Algebra ArtinGaloisStruct462 Ω] {g : ℕ} (i : F →ₐ[ArtinGaloisStruct462] Φ) (l : Φ →ₐ[ArtinGaloisStruct462] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : IsArtinGaloisEqPred516 i (mvpolyPolyDerivDef_50 w l) x) : IsArtinGaloisEqPred516 (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem artin_galois_prop_lem_802 {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end ArtinGaloisNs1834

private theorem artin_galois_prop_lem_2644 (hC : PolynomialRingsNs2126.PolynomialRingsNs1914) (hX : ArtinGaloisNs1834.ArtinGaloisStruct160)
    (hR : ArtinGaloisNs1834.ArtinGaloisStruct588) : IsCoreArithmeticEqPred712 := by
  intro _ h_step_hyp_60682 prop_fld_480 h_step_hyp_46990 F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u mvpoly_poly_tot_deg_le_lem_206 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_step_hyp_27886 h_step_hyp_28100 h_supp_mem_hyp_54 h_step_hyp_34952
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun val_fld_1682 z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun polynomial_rings_mem_of_mvpoly_poly_lem_170 z
  have hwl : IsArtinGaloisExistsPred20 s (mvpolyPolyDerivDef_50 w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨IsPolynomialRingsExistsPred124, h_le_hyp_12414⟩ := h_step_hyp_27886
  obtain ⟨sumDef_210, h_mem_hyp_1064⟩ := h_step_hyp_28100
  have h_eq_hyp_696 : IsArtinGaloisEqPred516 e w (b ∘ IsPolynomialRingsExistsPred124) := (prop_fld_480 F E Ω b e s w hw h_supp_mem_hyp_54).2.1 g IsPolynomialRingsExistsPred124 h_le_hyp_12414.matrix_linear_dvd_of_ideal_prime_lem
  have h_eq_hyp_8288 := (PolynomialRingsNs2126.polynomial_rings_eq_lem_5180 E Ω (e : E →+* Ω) w g (b ∘ IsPolynomialRingsExistsPred124) fun j => h_le_hyp_12414.frame.mem j).1 h_eq_hyp_696
  have h_cont_hyp_150 : IsArtinGaloisEqPred516 i₁ (mvpolyPolyDerivDef_50 w l) (c ∘ sumDef_210) :=
    (prop_fld_480 F F Φ c i₁ s (mvpolyPolyDerivDef_50 w l) hwl h_step_hyp_34952).2.1 g sumDef_210 h_mem_hyp_1064.matrix_linear_dvd_of_ideal_prime_lem
  have h_step_hyp_30264 : IsArtinGaloisEqPred516 (e.comp u) w ((l.comp c) ∘ sumDef_210) := val_fld_1682 ▸ ArtinGaloisNs1834.artin_galois_prop_lem_2920 i₁ l w _ h_cont_hyp_150
  have h_eq_hyp_2388 := (PolynomialRingsNs2126.polynomial_rings_eq_lem_5180 F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ sumDef_210)
    fun j => h_mem_hyp_1064.frame.mem j).1 h_step_hyp_30264
  have h_step_hyp_2846 : PolynomialRingsNs2126.IsValAbsLePred2 w (Set.range ((e.comp u) : F →+* Ω)) ≤ PolynomialRingsNs2126.IsValAbsLePred2 w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have h_step_hyp_30118 : WittSubspaceNs64 s (mvpolyPolyDerivDef_50 w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → ArtinGaloisStruct462, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := h_supp_mem_hyp_54 n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have h_step_hyp_43992 : IsArtinGaloisPropPred150 i₂ i₁ := Dual.MatrixLinearNs2070.matrix_linear_eq_lem_13442 _ _ _ _ _ _ _ _ mvpoly_poly_tot_deg_le_lem_206
  have h_step_hyp_32650 : IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 (mvpolyPolyDerivDef_50 w l) i₂) := by
    have e2 : mvpolyPolyDerivDef_50 (mvpolyPolyDerivDef_50 w l) i₂ = mvpolyPolyDerivDef_50 w b := by
      rw [← polynomial_rings_mem_of_mvpoly_poly_lem_170]
      rfl
    rw [e2]
    exact ⟨IsPolynomialRingsExistsPred124, h_le_hyp_12414⟩
  have h_eq_hyp_7502 := (h_step_hyp_46990 F F Φ i₂ i₁ s (mvpolyPolyDerivDef_50 w l) hwl g h_step_hyp_43992 h_step_hyp_32650 h_step_hyp_30118).1
  set S : Set Φ := i₂ '' {x | mvpolyPolyDerivDef_50 w l (i₂ x) ≤ 1} ∪ i₁ '' {x | mvpolyPolyDerivDef_50 w l (i₁ x) ≤ 1}
  have h_mem_hyp_42 : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set h_step_hyp_17918 : Subfield κ := PolynomialRingsNs2126.IsValAbsLePred2 w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField h_step_hyp_17918 κ := IntermediateField.adjoin h_step_hyp_17918 (Set.range (PolynomialRingsNs2126.polynomialRingsDef_1170 w ∘ b ∘ IsPolynomialRingsExistsPred124))
  have h_subset_hyp_6 : (Subfield.closure (Set.range (PolynomialRingsNs2126.polynomialRingsDef_1170 w ∘ b ∘ IsPolynomialRingsExistsPred124)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin h_step_hyp_17918 _)
  have hsub : Subfield.closure (PolynomialRingsNs2126.polynomialRingsDef_1170 w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact ArtinGaloisNs1834.artin_galois_prop_lem_802 _ h_step_hyp_17918 M h_subset_hyp_6 (hC F Ω b s w g IsPolynomialRingsExistsPred124 h_le_hyp_12414 x ((h2 x) ▸ hx))
    · rw [h1]
      have h_step_hyp_2472 : PolynomialRingsNs2126.polynomialRingsDef_1170 w (e (u x)) ∈ h_step_hyp_17918 :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have h_step_hyp_10622 : PolynomialRingsNs2126.polynomialRingsDef_1170 w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, h_step_hyp_2472⟩
      exact isAlgebraic_algebraMap (⟨_, h_step_hyp_10622⟩ : M)
  have h_step_hyp_21290 : ∀ j, IsAlgebraic M ((PolynomialRingsNs2126.polynomialRingsDef_1170 w ∘ (l.comp c) ∘ sumDef_210) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S h_mem_hyp_42 h_eq_hyp_7502 (c (sumDef_210 j)) (h_mem_hyp_1064.frame.mem j)))
  have h_eq_hyp_2032 := hX κ h_step_hyp_17918 (PolynomialRingsNs2126.IsValAbsLePred2 w (Set.range (e : E →+* Ω))) g _ _ h_step_hyp_2846 h_eq_hyp_2388 h_eq_hyp_8288 h_step_hyp_21290
  have hG : IsArtinGaloisEqPred516 e w ((l.comp c) ∘ sumDef_210) :=
    (PolynomialRingsNs2126.polynomial_rings_eq_lem_5180 E Ω (e : E →+* Ω) w g ((l.comp c) ∘ sumDef_210) fun j => h_mem_hyp_1064.frame.mem j).2 h_eq_hyp_2032
  exact h_step_hyp_60682 F E Ω (l.comp c) e s w hw g sumDef_210 ⟨sumDef_210, h_mem_hyp_1064⟩ hG

public theorem artin_galois_eq_lem_4048 : IsCoreArithmeticEqPred712 :=
  artin_galois_prop_lem_2644 PolynomialRingsNs2126.polynomial_rings_eq_lem_5548 ArtinGaloisNs1834.artin_galois_eq_lem_1692 ArtinGaloisNs1834.core_arithmetic_eq_lem_23870

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
