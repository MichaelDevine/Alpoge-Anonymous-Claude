module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.MatrixLinear.CoreArithmeticNs2054Matrix186
public import Proofs.SchemesCurves.CoreArithmeticNs2054SchemesCurvesEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem val_le_lem_56 (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (h_mem_hyp_1942 : ∀ c, τ c ∈ S) (hτ : P.matrixDetDef_90 τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.matrixDetDef_90 u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, PolynomialRingsNs858.CoreArithmeticNs2054.sumDef_398 P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, h_mem_hyp_1942 c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.matrixDetDef_90 fun l => (w l : P.K))
  have coeff_ne_zero_of_val_lem : P.matrixDetDef_90 (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, h_mem_hyp_1942 c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, coeff_ne_zero_of_val_lem, fun l a ha => ?_⟩
  have h := PolynomialRingsNs858.CoreArithmeticNs2054.matrix_linear_eq_lem_9852 P (fun l => (w l : P.K)) coeff_ne_zero_of_val_lem l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have mvpoly_poly_ideal_exists_lem_42 : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [mvpoly_poly_ideal_exists_lem_42] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq coeff_ne_zero_of_val_lem h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem prod_eq_lem_342 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) :
    P.matrixDetDef_90 (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.matrixDetDef_90, h, Matrix.det_diagonal]

theorem artin_galois_prop_lem_1462 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : IsWittSubspaceLePred70 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_1890 hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.adjoin_x ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem inf_place_fin_place_eq_zero_lem (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.adjoin_x]⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
