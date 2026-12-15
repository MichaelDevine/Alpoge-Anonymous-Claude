import Proofs.PolynomialRings.EffectiveFormPolynomialRingsEqPart7
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs332
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

abbrev PolynomialRingsNs748 (Γ : ComplexAnalyticNs64) : ComplexAnalyticNs64 := Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4.abelian_heights_le_lem_14 fun _ => B

def polynomialRingsDef_176 (Γ : ComplexAnalyticNs64) : Hom (PolynomialRingsNs748 Γ) Γ := (Hom.polynomialRingsDef_836 Γ.polynomial_rings_eq_of_mvpoly_poly_lem_4 _).trans (Hom.linear_recurrence_eq_lem_8 Γ)

abbrev polynomialRingsDef_744 (Γ : ComplexAnalyticNs64) : ComplexAnalyticNs64 := (PolynomialRingsNs748 Γ).abelian_heights_le_lem_14 fun _ => Bool × B

def mvpolyPolyDef_370 (Γ : ComplexAnalyticNs64) : Hom (polynomialRingsDef_744 Γ) Γ := (Hom.polynomialRingsDef_836 (PolynomialRingsNs748 Γ) _).trans (polynomialRingsDef_176 Γ)

theorem mvpoly_poly_iff_lem_136 (y : ℕ × ℕ → ℂ) : matrix_linear_eq_of_mvpoly_poly_lem_274 0 y = MvPolynomial.C (y (0, 0)) := by simp [matrix_linear_eq_of_mvpoly_poly_lem_274]

theorem polynomial_rings_iff_lem_260 {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem polynomial_rings_ne_zero_lem_190 (hR : CoreArithmeticNs42) (hP : IrredMvpolyPolyStruct) {C0 : ArtinGaloisNs1732} {n : ℕ} (hn : C0.PolynomialRingsLemmasNs n) {f g : C0.K} {D : ℕ}
    (hf : mvpolyPolyDef_1002 ℂ f + (n + 1) ^ 2 ≤ D) (hg : mvpolyPolyDef_1002 ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.linearRecurrenceDef D (fun w => v (true, w)) ∧ g = C0.linearRecurrenceDef D (fun w => v (false, w)) ∧
      aeval C0.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, matrix_linear_mem_lem_1776⟩ := polynomial_rings_exists_lem_734 hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, matrix_linear_ne_zero_lem_38⟩ := polynomial_rings_exists_lem_734 hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩

def coreArithmeticDef_1900 (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem polynomial_rings_eq_lem_3894 (C0 : ArtinGaloisNs1732) (i : Fin 2) :
    C0.linearRecurrenceDef 1 (fun q => if q = (true, coreArithmeticDef_1900 i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [ArtinGaloisNs1732.linearRecurrenceDef, matrix_linear_eq_of_mvpoly_poly_lem_274, Finset.sum_product, Finset.sum_range_succ, coreArithmeticDef_1900]

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hP : IrredMvpolyPolyStruct) (hR : CoreArithmeticNs42)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
include hD hT hP hR

theorem polynomial_rings_eq_lem_2736 (hC : ConvexMeasureNs1422 Γ C) {D : Γ.P → ℕ} (coreArithmeticDef_2268 : ArtinGaloisNs2378 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : PolynomialRingsNs1110 Γ (fun _ => B) y) :
    ArtinGaloisNs1644 Γ C fun π x => (C π x).linearRecurrenceDef (D π) (y π x) := by
  obtain ⟨n, mkPlacedTensor, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((ArtinGaloisNs2378.const 4).mul coreArithmeticDef_2268).mul mkPlacedTensor, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    polynomial_rings_eq_lem_6034 hD hT hP (hC.pull (polynomialRingsDef_176 Γ)) (coreArithmeticDef_2268.comp (polynomialRingsDef_176 Γ).core_arithmetic_prop_of_prime_lem_8) (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') (PolynomialRingsNs1110.pull hy (polynomialRingsDef_176 Γ))
      (hD.var _)⟩

theorem polynomial_rings_prop_of_finrank_lem (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    ∃ D : Γ.P → ℕ, ArtinGaloisNs2378 D ∧ (∀ π x, mvpolyPolyDef_1002 ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, mvpolyPolyDef_1002 ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨mkPlacedTensor, -⟩ := hC.1.choose_spec
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
  obtain ⟨e', h_step_hyp_18858, matrix_linear_eq_zero_lem_1192⟩ := hψ.1
  exact ⟨_, (core_arithmetic_eq_lem_17194.add h_step_hyp_18858).add ((mkPlacedTensor.add (ArtinGaloisNs2378.const 1)).pow (ArtinGaloisNs2378.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((matrix_linear_eq_zero_lem_1192 π x).trans (Nat.le_add_left _ _)) _⟩

theorem polynomial_rings_eq_lem_5132 (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    PolynomialRingsNs30 Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, coreArithmeticDef_2268, h_nat_deg_hyp_6, -⟩ := polynomial_rings_prop_of_finrank_lem hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have h_step_hyp_2444 := coreArithmeticDef_2268.comp (Hom.polynomialRingsDef_836 Γ fun _ => B).core_arithmetic_prop_of_prime_lem_8
  refine PolynomialRingsNs30.congr (polynomial_rings_exists_lem_80 hD (R := fun π x v => φ π x = (C π x).linearRecurrenceDef (D π) v ∧ ψ π x = (C π x).linearRecurrenceDef (D π) v)
    (hD.and (polynomial_rings_eq_lem_7222 hD (hφ.pull (Hom.polynomialRingsDef_836 Γ _)) h_step_hyp_2444 (hD.var _))
      (polynomial_rings_eq_lem_7222 hD (hψ.pull (Hom.polynomialRingsDef_836 Γ _)) h_step_hyp_2444 (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hR _ _ (hn π x)).2 _ _ (h_nat_deg_hyp_6 π x)
  exact ⟨v, core_arithmetic_eq_lem_15176, h ▸ core_arithmetic_eq_lem_15176⟩

theorem polynomial_rings_eq_lem_570 (hC : ConvexMeasureNs1422 Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : PolynomialRingsNs1346 Γ a) :
    ArtinGaloisNs1644 Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : PolynomialRingsNs1110 Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.IsArtinGaloisLtPred2 fun _ => B) fun p => p.2 = (true, 0, 0)) (PolynomialRingsNs1346.pull ha (Hom.polynomialRingsDef_38 Γ _))
      (hT.ite (hD.pure (Γ := Γ.IsArtinGaloisLtPred2 fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact ArtinGaloisNs1644.congr (polynomial_rings_eq_lem_2736 hD hT hP hR hC (ArtinGaloisNs2378.const 0) hy) fun π x => by simp [ArtinGaloisNs1732.linearRecurrenceDef, mvpoly_poly_iff_lem_136]

theorem polynomial_rings_eq_lem_1546 (hC : ConvexMeasureNs1422 Γ C) (j : Γ.P → Fin 2) : ArtinGaloisNs1644 Γ C fun π x => (C π x).z (j π) := by
  have hy : PolynomialRingsNs1110 Γ (fun _ => B) fun π _ q => if q = (true, coreArithmeticDef_1900 (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.IsArtinGaloisLtPred2 fun _ => B) fun p => p.2 = (true, coreArithmeticDef_1900 (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact ArtinGaloisNs1644.congr (polynomial_rings_eq_lem_2736 hD hT hP hR hC (ArtinGaloisNs2378.const 1) hy) fun π x => (polynomial_rings_eq_lem_3894 (C π x) (j π)).symm

end
end PolynomialRingsNs332
end Arithmetic2.EffectiveForm

