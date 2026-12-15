import Proofs.AbelianHeights.CoreArithmeticNs1418ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 MvPolynomial
structure SchemesCurvesNs450 : Prop where
  val_fld_4024 : MatrixLinearNs2372.ArtinGaloisNs94
  val_fld_1194 : MatrixLinearNs2372.MatrixLinearNs992
  val_fld_1554 : MatrixLinearNs2372.MatrixLinearNs2856
  val_fld_6634 : MatrixLinearNs2372.ArtinGaloisNs2432
  val_fld_6048 : MatrixLinearNs2372.PolynomialRingsNs2336
  val_fld_4386 : MatrixLinearNs2372.IsMatrixLinearIffPred70
  val_fld_4848 : MatrixLinearNs2372.IsAbsExistsPred70
  val_fld_3636 : MatrixLinearNs2372.MatrixLinearNs2
  val_fld_4652 : MatrixLinearNs2372.IsMatrixLinearExistsPred50
  val_fld_460 : MatrixLinearNs2372.F.InjStruct50
  val_fld_2068 : MatrixLinearNs2372.F.CoreArithmeticNs124
  val_fld_1576 : MatrixLinearNs2372.F.CoreArithmeticNs234
  val_fld_1230 : MatrixLinearNs2372.F.PolynomialRingsNs1298
  val_fld_4112 : MatrixLinearNs2372.F.ArtinGaloisStruct496
  val_fld_2810 : MatrixLinearNs2372.F.WittSubspaceWeightNs10
  val_fld_3504 : MatrixLinearNs2372.F.BinaryPolynomial
  val_fld_6206 : MatrixLinearNs2372.F.MatrixLinearNs1854
  val_fld_4468 : MatrixLinearNs2372.F.ArtinGaloisNs2836
  val_fld_3218 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448
  val_fld_6430 : MatrixLinearNs2372.F.IsAbsExistsPred170
  val_fld_3482 : MatrixLinearNs2372.ArtinGaloisStruct8
  val_fld_5342 : MatrixLinearNs2372.IsAbsIffPred14
  val_fld_3252 : MatrixLinearNs2372.MatrixLinearNs352
  val_fld_1930 : MatrixLinearNs2372.PolynomialRingsNs1402
  val_fld_5100 : MatrixLinearNs2372.IsMatrixLinearIffPred44
  val_fld_952 : MatrixLinearNs2372.IsMatrixLinearEqPred1230

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def PolynomialRingsNs2300 (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, PolynomialRingsNs232 K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def IsCardExistsPred92 (sp : A → Set A) (CoreArithmeticNs2664 : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, PolynomialRingsNs2300 X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.polynomial_rings_iff_lem_218 θ) (sp p) = r ∧ ∃ N ≤ T, CoreArithmeticNs2664 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.CoreArithmeticNs78 X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem PolynomialRingsNs2300.submodule_mem_lem_6 {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : PolynomialRingsNs2300 X θ K δ V) (hK : K ⊆ K') :
    F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem PolynomialRingsNs2300.abs_le_lem_6 {K : Set ℂ} {δ : ℕ} {V : Set A} (h : PolynomialRingsNs2300 X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : PolynomialRingsNs2300 X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end CoreArithmeticNs1418
