module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart98
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsEqZero
public import Proofs.CoreArithmetic.CoreArithmeticNs2052SumZmodEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs752
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatorics_graph_eq_zero_lem_106 {K : Type} [Field K] (V : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, towerBound → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (coreArithmeticDef_1216 V Z t).integrable_integral_eq_of_tendsto_lem = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.integrable_integral_eq_of_tendsto_lem = 0) → (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using FilteredRingGrading.convex_measure_eq_zero_lem_854
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold coreArithmeticDef_1216 core_arithmetic_prop_lem_1546
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [FilteredRingGrading.integral_le_lem_12, AnalyticZeroFree.combinatorics_graph_eq_zero_lem_344 V (hL j), mul_zero]

theorem artin_galois_eq_lem_4950 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (h_le_hyp_4652 : MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : artinGaloisDef_310 p ∣ ω) (s : (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + artinGaloisDef_854 p (W α) o) (fun o γ => X γ o) ∧
      CombinatoricsGraphNs454 (fun α o => p.1.ι (s (fun γ => X γ o) α) + artinGaloisDef_854 p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := AnalyticZeroFree.Field.CoreArithmeticNs2052.IdealPrimeStruct38 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 h_le_hyp_4652
  have hE : MatrixLinearNs1134 fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hW _
  have h_step_hyp_42726 : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    h_step_hyp_26658.symm.mono (fun o o' h => by simp only [h]) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hS := Indep.wittSubspaceDef_454 hE h_step_hyp_42726 fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + artinGaloisDef_854 p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _), ?_⟩
  have hF := (convex_measure_iff_lem_316.1 hS.1).2
  have hc := core_arithmetic_eq_lem_23552 hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem artin_galois_prop_lem_148 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {IsFinrankSubmoduleExistsPred4 : WittSubspaceNs122} (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → towerBound → PrimeZmodPrimeStruct p.1.P)
    (hY : Y = (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) ∨ Y = fun α => artinGaloisDef_854 p (W α)) :
    w.toConvexMeasureReductionNs.primeDef_126 p (coreArithmeticDef_1216 w.W Y t ⊞₂ IsFinrankSubmoduleExistsPred4.top w.W) = coreArithmeticDef_1216 (w.A.res p.1.P) Y t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P) := by
  have h_finite_hyp_74 : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ CombinatoricsGraphNs454 Y := by
    rcases hY with rfl | rfl
    · have := artin_galois_eq_lem_4950 w p hG.val_fld_4476 hG.dvd fun x α => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (x (pos α))
      simpa only [artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058] using this
    · have := artin_galois_eq_lem_4950 w p hG.val_fld_4476 hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := h_finite_hyp_74
  have h_step_hyp_25244 : ∀ α, Loc (Y α) := hF.1
  have h_step_hyp_11428 : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : IsFinrankSubmoduleExistsPred4.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o α => X (pos α) o) := by
    unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
    rw [hBX]
  have h_mem_hyp_2526 : IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
    rw [hBX]
  rw [htop, h_mem_hyp_2526, ArtinGaloisNs548.combinatorics_graph_eq_of_prime_lem_90 w p (AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402.disjoint_exists_lem_42 w.toConvexMeasureReductionNs Y t h_step_hyp_25244)
    (combinatorics_graph_eq_zero_lem_106 w.W h_step_hyp_25244 t) h_step_hyp_11428 hBX.core_arithmetic_eq_lem_236, AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_2588 (w := w) p hF h_step_hyp_25244 t]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs752

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1576
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_148 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {IsFinrankSubmoduleExistsPred4 : WittSubspaceNs122} (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → towerBound → PrimeZmodPrimeStruct p.1.P)
    (hY : Y = (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) ∨ Y = fun α => artinGaloisDef_854 p (W α)) :
    w.toConvexMeasureReductionNs.primeDef_126 p (coreArithmeticDef_1216 w.W Y t ⊞₂ IsFinrankSubmoduleExistsPred4.top w.W) = coreArithmeticDef_1216 (w.A.res p.1.P) Y t ⊞₂ IsFinrankSubmoduleExistsPred4.top (w.A.res p.1.P) :=
  ArtinGaloisNs752.artin_galois_prop_lem_148 hG hBX t Y hY

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1576
