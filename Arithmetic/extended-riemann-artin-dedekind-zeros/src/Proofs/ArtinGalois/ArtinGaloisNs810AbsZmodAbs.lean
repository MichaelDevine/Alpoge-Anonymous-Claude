module

public import Proofs.ArtinGalois.ArtinGaloisNs1098MatrixMatrix250
public import Proofs.CoreArithmetic.ConvexMeasureNs1502CoreArithmetic680

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs810
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsAbsZmodAbsMemPred {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, convexMeasureDef_696 D (q i)) :
    ∀ i, convexMeasureDef_696 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def IsAbsZmodPropPred6 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, convexMeasureDef_696 D (q i)) :
    ∀ i, convexMeasureDef_696 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def IsArtinGaloisPropPred118 (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, convexMeasureDef_696 D (q i)) ≃ (∀ i, convexMeasureDef_696 D (q i)) where
  toFun := IsAbsZmodAbsMemPred S q
  invFun := IsAbsZmodPropPred6 S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [IsAbsZmodAbsMemPred, IsAbsZmodPropPred6, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [IsAbsZmodAbsMemPred, IsAbsZmodPropPred6, hk]

theorem artin_galois_eq_lem_3708 (E : SchemesCurvesNs564 L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → ConvexMeasureNs884 L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (hF : ∀ i, E.ArtinGaloisNs1154 m (a i) (q i))
    (hU : E.IsArtinGaloisPropPred54 X) : MatrixLinearNs2036.ConvexMeasureFlatNs2 Finset.univ fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i) := by
  have := E.w.artin_galois_eq_lem_1964
  obtain ⟨h_step_hyp_61630, h_step_hyp_26658⟩ := (convex_measure_iff_lem_316 (E := fun i => X i)).1 hU
  have hN : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ∧ ConvexMeasureConeNs2 (X i) (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.coreArithmeticDef_824 _ (ArtinGaloisNs1098.artin_galois_prop_lem_3100 E (hF i)) (hF i).2.2.2.2 (h_step_hyp_61630 i),
      E.ℛ.fix _ (ArtinGaloisNs1098.artin_galois_prop_lem_3100 E (hF i)) (hF i).2.2.2.2 (h_step_hyp_61630 i)⟩
  let Z : ν → towerBound → (Σ i, convexMeasureDef_696 E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, ConvexMeasureConeNs2 (Z i) (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_step_hyp_33310 : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => h_step_hyp_26658.1 i.1, fun cc => ?_⟩
    have h1 := h_step_hyp_26658.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => card_abs_prod_le_lem fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 fun i : (Finset.univ : Finset ν) => Z i :=
    AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_step_hyp_33310 (fun α x => (⟨α.1, x⟩ : Σ i, convexMeasureDef_696 E.w.D (q i)))
  exact MatrixLinearNs2036.convex_measure_eq_lem_4064 IsConvexMeasureExistsPred82 (fun i _ => ⟨(hN i).1, hfix i⟩)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs810

end
