module

public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.CoreArithmetic.CoreArithmeticNs2052SumZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1576
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinatorics_graph_eq_of_inj_lem_6 {K : Type} [Field K] (M : ConvexMeasureNs210 K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : towerBound → Γ) : IsMvpolyPolyIdealEqZeroPred12 M (fun o => f (Y o)) = IsMvpolyPolyIdealEqZeroPred12 M Y :=
  convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem artin_galois_prop_lem_1368 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) {IsFinrankSubmoduleExistsPred4 : WittSubspaceNs122} (hBX : IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    coreArithmeticDef_1216 w.W (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t ⊞₂ IsFinrankSubmoduleExistsPred4.top w.W =
      coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (W α)) t ⊞₂ IsFinrankSubmoduleExistsPred4.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.artin_galois_eq_lem_1964
  obtain ⟨R, _, e, he⟩ := AnalyticZeroFree.Field.CoreArithmeticNs2052.IdealPrimeStruct38 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : towerBound → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (W α o)) with h_step_hyp_46612
  set Z : towerBound → ∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α)) := fun o α => X (pos α) o with h_step_hyp_32496
  set f : (∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z α)) with h_step_hyp_24744
  obtain ⟨-, h_le_hyp_8298, h_le_hyp_4652⟩ := convex_measure_iff_lem_102.1 hG.val_fld_4476
  have h_step_hyp_57612 : MatrixLinearNs1134 E := by
    have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_8298
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (convex_measure_iff_lem_102.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, h_step_hyp_46612]
    rwa [h4] at h3
  have h_step_hyp_30520 : Indep E Z := by
    refine h_le_hyp_4652.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [h_step_hyp_46612, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [h_step_hyp_32496, this]
  have hx := (AnalyticZeroFree.Field.Quantitative.convex_measure_prop_lem_406 (h := w.toConvexMeasureReductionNs) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := AnalyticZeroFree.Field.Quantitative.zmod_eq_lem_122 (h := w.toConvexMeasureReductionNs) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := convex_measure_eq_lem_4232 hx hle h_step_hyp_57612 h_step_hyp_30520 f
  rw [one_smul] at key
  have htop : IsFinrankSubmoduleExistsPred4.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W Z := WittSubspaceNs122.Is.top hBX
  rw [htop]
  have hl : coreArithmeticDef_1216 w.W (fun α o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) t =
      coreArithmeticDef_1216 w.toConvexMeasureReductionNs.W (fun α o => (E o + f (Z o)) α) t := by
    unfold coreArithmeticDef_1216
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    congr 1
    show IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => artinGaloisDef_854 p (X (pos α)) o + artinGaloisDef_854 p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [h_step_hyp_46612, h_step_hyp_24744, h_step_hyp_32496, Pi.add_apply, map_add, RingHom.kerLift_mk, artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058]
      exact add_comm _ _
    rw [this]
    exact combinatorics_graph_eq_of_inj_lem_6 _ _ (RingHom.kerLift_injective _) _
  have hr : coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (W α)) t = coreArithmeticDef_1216 w.toConvexMeasureReductionNs.W (fun α o => E o α) t := by
    unfold coreArithmeticDef_1216
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    congr 1
    show IsMvpolyPolyIdealEqZeroPred12 w.W (artinGaloisDef_854 p (W α)) = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => E o α)
    have : artinGaloisDef_854 p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [h_step_hyp_46612, RingHom.kerLift_mk, artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058]
    rw [this]
    exact combinatorics_graph_eq_of_inj_lem_6 _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs1576
