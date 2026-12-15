import Proofs.CoreArithmetic.AllDegreesFormAbsMemZmod
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs812AbsEq1156
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs2322CombinatoricsGraphIff
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmetic2576
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs812CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticEqPart5

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

variable {T : WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {A : Type} [Fintype A]

theorem core_arithmetic_prop_of_abs_zmod_lem (L : CoreArithmeticNs940 T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : MatrixLinearNs104 T s m) (core_arithmetic_prop_of_abs_lem_6 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : MatrixZmodStruct10 W T.n) (Z : A → towerBound → ZMod (p ^ T.n)) (wr : G.MatrixLinearNs1586 T.dep → A → WittSubspaceNs46 p) (σ : ℝ)
    (Y : T.V → T.ι → WittSubspaceNs46 p) (hY : Y T.o = 0)
    (h_abs_mem_hyp_16 : ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, |ConvexMeasureNs2062.val (x.eval L.val) -
      ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : ArtinGaloisNs1088 T => Y v.1)).eval (matrixDef_172 ξ Z wr σ))| ≤
        absDef_456 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.IsPolynomialRingsLePred6 T (fun x x' => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y x) (wittSubspaceDef_966 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have h_eq_hyp_1614 := CombinatoricsGraphNs812.core_arithmetic_eq_lem_21142 CombinatoricsGraphNs812.abs_eq_lem_1156
  have h_eq_hyp_4186 := core_arithmetic_le_lem_4060 h_eq_hyp_1614 combinatorics_graph_eq_lem_4068 combinatorics_graph_le_lem_70 combinatorics_graph_le_lem_138 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682
  have hPl := core_arithmetic_eq_lem_10970 h_eq_hyp_1614 h_eq_hyp_4186 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have hR := core_arithmetic_eq_lem_8570 hPl CombinatoricsGraphNs812.abs_eq_lem_1156 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 CombinatoricsGraphNs812.abs_eq_lem_506
    CombinatoricsGraphNs812.core_arithmetic_mem_lem_698 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have hrd := abs_mem_of_zmod_lem L hH hε le_rfl ξ Z wr σ Y hY h_abs_mem_hyp_16
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have h_eq_hyp_6812 := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨core_arithmetic_exists_lem_828, core_arithmetic_eq_lem_3242⟩ := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := matrix_linear_eq_lem_8968 f hf
    exact ⟨mul_nonneg core_arithmetic_exists_lem_828 hg0, (mul_le_mul core_arithmetic_eq_lem_3242 hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨val_fld_5594, hC⟩ :=
    abs_le_lem_1204 r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_le_lem_480⟩ := hrd r hr
  have ht := core_arithmetic_eq_lem_23752 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S) (wittSubspaceDef_966 ξ Z wr σ s Y f.P))
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S)
      (wittSubspaceDef_966 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z wr σ s Y r.S) (wittSubspaceDef_966 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 norm_le_lem_480 h_eq_hyp_6812
  exact ht.trans (add_le_add le_rfl (core_arithmetic_le_lem_5138 T.k m _ r.γ s.N hk hH.k hH.core_arithmetic_mem_lem_184 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806))

end Arithmetic2.AllDegreesForm
