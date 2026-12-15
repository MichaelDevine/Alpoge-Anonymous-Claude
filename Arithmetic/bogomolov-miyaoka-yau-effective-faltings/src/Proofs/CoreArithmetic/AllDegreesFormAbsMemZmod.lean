import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart13
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticPrime
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphIff
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticLePart2

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable {T : WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : MatrixLinearNs370.primeZmodDef_40 p} {A : Type} [Fintype A]

theorem abs_mem_of_zmod_lem (L : CoreArithmeticNs940 T s m dp w ε) (hH : MatrixLinearNs104 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : MatrixZmodStruct10 W T.n) (Z : A → towerBound → ZMod (p ^ T.n))
    (wr : G.MatrixLinearNs1586 T.dep → A → WittSubspaceNs46 p) (σ : ℝ) (Y : T.V → T.ι → WittSubspaceNs46 p) (hY : Y T.o = 0)
    (h_abs_mem_hyp_16 : ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, |ConvexMeasureNs2062.val (x.eval L.val) -
      ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : ArtinGaloisNs1088 T => Y v.1)).eval (matrixDef_172 ξ Z wr σ))| ≤
        absDef_456 x * ε) :
    ∀ r ∈ T.rules,
      |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S) (wittSubspaceDef_966 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P) -
          ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S) (wittSubspaceDef_966 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S)
            (wittSubspaceDef_966 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, h_mem_hyp_1694⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_6760 combinatorics_graph_eq_lem_4776 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T s m hH
  have log_height_finrank_log_le_lem_8 : ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, (absDef_456 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V)), up T s b u ∈ IsCombinatoricsGraphIffPred16 T s →
      (up T s b u ⊓ up T s b' u') ∈ IsCombinatoricsGraphIffPred16 T s →
      |ConvexMeasureNs2062.rel (L.ev T b u) (L.ev T b' u') -
          ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y u) (wittSubspaceDef_966 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [core_arithmetic_eq_of_zmod_lem_204 ξ Z wr σ s Y hY b u, core_arithmetic_eq_of_zmod_lem_204 ξ Z wr σ s Y hY b' u']
    exact (core_arithmetic_eq_lem_11592 _ _ _ _ (w * ε) (w * ε) ((h_abs_mem_hyp_16 _ h₁).trans (log_height_finrank_log_le_lem_8 _ h₁))
      ((h_abs_mem_hyp_16 _ h₂).trans (log_height_finrank_log_le_lem_8 _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, matrix_linear_eq_lem_8968⟩ := h_mem_hyp_1694 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (matrix_linear_eq_lem_8968 f hf).1, key _ _ _ _ hS (matrix_linear_eq_lem_8968 f hf).2⟩⟩

end Arithmetic2.AllDegreesForm
