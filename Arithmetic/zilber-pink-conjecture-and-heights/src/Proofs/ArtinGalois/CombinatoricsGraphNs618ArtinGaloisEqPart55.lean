module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ConvexMeasure.FieldZmod366

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_5504 {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (towerBound → convexMeasureDef_696 D a) = (towerBound → convexMeasureDef_696 D b))
    (f : towerBound → convexMeasureDef_696 D a) (o : towerBound) : cast h f o = cast (congrArg (convexMeasureDef_696 D) hab) (f o) := by
  subst hab; rfl

def IsArtinGaloisMemPred52 {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, convexMeasureDef_696 D (IsArtinGaloisMemPred70 S N N' α)) ≃ ((a : {α // α ∈ S}) → convexMeasureDef_696 D (N' a)) × ((a : {α // α ∉ S}) → convexMeasureDef_696 D (N a)) where
  toFun f := (fun a => cast (by simp [IsArtinGaloisMemPred70, a.2]) (f a), fun a => cast (by simp [IsArtinGaloisMemPred70, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [IsArtinGaloisMemPred70, h]) (p.1 ⟨α, h⟩) else cast (by simp [IsArtinGaloisMemPred70, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem artin_galois_mem_lem_316 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) :
    (fun o α => IsArtinGaloisPropPred112 w S Y Y' α o) =
      fun o => (IsArtinGaloisMemPred52 S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [IsArtinGaloisPropPred112, h, dif_pos, IsArtinGaloisMemPred52, Equiv.coe_fn_symm_mk]
    exact artin_galois_eq_lem_5504 (by simp [IsArtinGaloisMemPred70, h]) _ _ _
  · simp only [IsArtinGaloisPropPred112, h, dif_neg, not_false_eq_true, IsArtinGaloisMemPred52, Equiv.coe_fn_symm_mk]
    exact artin_galois_eq_lem_5504 (by simp [IsArtinGaloisMemPred70, h]) _ _ _

theorem artin_galois_eq_lem_8768 (w : CombinatoricsGraphNs232 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : towerBound → Θ)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => IsArtinGaloisPropPred112 w S Y Y' α o) V) := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h ((IsArtinGaloisMemPred52 S N N').symm.prodCongr (Equiv.refl Θ))
  rw [artin_galois_mem_lem_316 w S Y Y']
  exact h'

theorem artin_galois_eq_lem_1218 (w : CombinatoricsGraphNs232 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α))
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    MatrixLinearNs1134 (fun o α => IsArtinGaloisPropPred112 w S Y Y' α o) := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (IsArtinGaloisMemPred52 S N N').symm
  rw [artin_galois_mem_lem_316 w S Y Y']
  exact h'

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
