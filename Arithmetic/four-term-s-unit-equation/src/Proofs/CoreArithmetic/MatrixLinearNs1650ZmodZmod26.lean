module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216
import Proofs.CoreArithmetic.CoreArithmeticNs196Zmod180

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] {η l : ℝ}

def zmodZmodDef_26 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  primeDef_210 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def zmodZmodDef_190 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  primeDef_210 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def zmodZmodDef_252 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem core_arithmetic_eq_lem_8818 (σ : convexMeasureDef_312) (a b c : W.M.F) (v : OnePoint (AlgClosureLoc6 p)) :
    σ • primeDef_210 a b c v = primeDef_210 (σ • a) (σ • b) (σ • c) v := by
  unfold primeDef_210
  split_ifs <;> rfl

theorem core_arithmetic_prop_of_zmod_lem_6 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (j : ℕ) {X Y : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    let x := ConvexMeasureNs1340.mul (lo η l).toNNReal (L.G (j + 1))
    let y := ConvexMeasureNs1340.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    submoduleDef p (primeDef_168 p) (zmodZmodDef_26 x y X Y) = submoduleDef p (primeDef_168 p) (zmodZmodDef_190 x y X Y) ∧
      ∀ s : ZMod p, dist (convexMeasureDef_844 p (primeDef_168 p) (zmodZmodDef_26 x y X Y) (linear_recurrence_le_lem p s)) (zmodZmodDef_252 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * absDef_16 η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • convexMeasureDef_566 η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.convex_measure_eq_lem_1910.eqv
  have mvpolyPolyMvpolyDef_202 : Eqv y := (O.matrix_linear_le_lem_282 h hG _).convex_measure_eq_lem_1910.eqv
  obtain ⟨σ, zmodDef_180, zmodDef_270⟩ := ConvexMeasureNs450.convex_measure_eq_lem_6604 hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => CoreArithmeticNs196.zmodDef_180 p j ω + c * CoreArithmeticNs196.zmodDef_270 p j ω := fun c => by
    rw [ex σ _ (hE.matrix_linear_eq_lem_2346 (c * ·)).computable_eq_lem_10, CoreArithmeticNs196.zmodDef_180, CoreArithmeticNs196.zmodDef_270, ← zmodDef_180, ← zmodDef_270]
    rfl
  have h_eq_hyp_4934 := sum 1
  simp only [one_mul] at h_eq_hyp_4934
  refine ⟨CoreArithmeticNs196.combinatorics_graph_eventually_lem_26 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨artin_galois_subset_lem_58, h_eq_hyp_8176⟩ := CoreArithmeticNs196.core_arithmetic_prop_lem_2046 h hG hx (.inl hs)
    obtain ⟨h_step_hyp_6864, h_step_hyp_25960⟩ := CoreArithmeticNs196.core_arithmetic_prop_lem_1914 h hG hx (.inl hs)
    simp only [CoreArithmeticNs196.combinatorics_graph_eq_lem_5756, zmodZmodDef_26, zmodZmodDef_190, core_arithmetic_eq_lem_8818, convex_measure_eq_lem_3814, ex σ _ hE.computable_eq_lem_10, ex σ _ hE.snd, mvpolyPolyMvpolyDef_202 σ _ hE.snd, h_eq_hyp_4934, zmodDef_180, zmodDef_270]
    exact O.zmod_eq_lem_280 h hG artin_galois_subset_lem_58 h_step_hyp_6864 (h_eq_hyp_8176.trans h_step_hyp_25960.symm)
  · rw [← dist_smul σ]
    simp only [CoreArithmeticNs196.combinatorics_graph_eq_lem_5756, zmodZmodDef_26, zmodZmodDef_252, core_arithmetic_eq_lem_8818, convex_measure_eq_lem_3814, ex σ _ hE.computable_eq_lem_10, ex σ _ hE.snd, mvpolyPolyMvpolyDef_202 σ _ hE.snd, h_eq_hyp_4934, sum, zmodDef_180, zmodDef_270]
    exact CoreArithmeticNs196.core_arithmetic_prop_of_zmod_lem_4 h hG hx s

end PlacedTensorLiouville.MatrixLinearNs1650
