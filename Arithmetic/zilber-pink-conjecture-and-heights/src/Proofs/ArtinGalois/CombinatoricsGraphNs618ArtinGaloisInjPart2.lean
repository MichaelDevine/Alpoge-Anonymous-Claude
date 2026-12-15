module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_inj_lem_32 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 (fun o γ => X γ o)) (scheme_eq_lem_284 : κ → ν)
    (hinj : Function.Injective scheme_eq_lem_284) (witt_subspace_eq_zero_lem_174 : ∀ α, Λ.part (scheme_eq_lem_284 α) = 0) (hft : ∀ α, K.IsLogCardNeZeroPred2 (AlgebraicNumbers (scheme_eq_lem_284 α)))
    (X₀ : ∀ α, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))) (h_step_hyp_40824 : MatrixLinearNs1134 (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) fun α => X (scheme_eq_lem_284 α))) =
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) X₀)) := by
  classical
  have h_le_hyp_15192 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 hX).1
  let S := {γ : ν // γ ∉ Set.range scheme_eq_lem_284}
  let f : (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) → (∀ γ : S, convexMeasureDef_696 w.D (AlgebraicNumbers γ.1)) × (∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))) :=
    fun x => (fun γ => x γ.1, fun α => x (scheme_eq_lem_284 α))
  have hcast : ∀ (b : ∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))) (α α' : κ) (e : scheme_eq_lem_284 α' = scheme_eq_lem_284 α),
      cast (congrArg (fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range scheme_eq_lem_284
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range scheme_eq_lem_284 then
          cast (congrArg (fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : scheme_eq_lem_284 α ∈ Set.range scheme_eq_lem_284 := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let IsArtinGaloisLtPred82 := Equiv.ofBijective f hf
  have hAB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (γ : S) => X γ.1 o) (fun o α => X (scheme_eq_lem_284 α) o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX IsArtinGaloisLtPred82
  let e2 := (IsArtinGaloisLtPred82.prodCongr (Equiv.refl (∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (scheme_eq_lem_284 α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have h_step_hyp_37416 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (scheme_eq_lem_284 α) o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_40824 e2
  obtain ⟨k, h_step_hyp_62032, h_zmod_hyp_30⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 hAB (MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_37416)
  have hoff : ∀ γ, γ ∉ Set.range scheme_eq_lem_284 → convex_measure_eq_lem_1760 k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun h_step_hyp_62032 o) ⟨γ, h⟩
  have h_finite_hyp_152 : ∀ α, convex_measure_eq_lem_1760 k (X (scheme_eq_lem_284 α)) = X₀ α := fun α => funext fun o => congrFun (congrFun h_zmod_hyp_30 o) α
  have matrix_linear_exists_lem_288 : k • Λ.IsConvexMeasureExistsPred2 X = Λ.IsConvexMeasureExistsPred2 X := by
    rw [ArtinGaloisNs2788.matrix_linear_exists_lem_1284 Λ X (fun γ => convex_measure_eq_lem_1760 k (X γ)) h_le_hyp_15192 k (fun γ => rfl)]
    unfold CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range scheme_eq_lem_284
    · obtain ⟨α, rfl⟩ := h
      simp [witt_subspace_eq_zero_lem_174 α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have h_step_hyp_48804 : k • K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) (fun α => X (scheme_eq_lem_284 α)) =
      K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) X₀ := by
    unfold CombinatoricsGraphNs232.ArtinGaloisNs2060.artinGaloisDef_1594
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [(K.U.IsPolyLtPred α _ _ _).eqv k _ (h_le_hyp_15192 (scheme_eq_lem_284 α)), h_finite_hyp_152 α]
  have h_step_hyp_26672 : ∀ y : w.W.M.F, w.primeDef_126 p (k • y) = k • w.primeDef_126 p y := fun y => ConvexMeasureReductionNs.convex_measure_eq_lem_7158 _ _ k y
  rw [← convex_measure_eq_lem_3466 k (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)), ← h_step_hyp_26672, ← h_step_hyp_26672, matrix_linear_exists_lem_288, h_step_hyp_48804]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
