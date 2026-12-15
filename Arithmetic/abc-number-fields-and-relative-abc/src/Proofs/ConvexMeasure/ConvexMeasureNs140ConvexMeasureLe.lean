module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDisjointEq54
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132
import Proofs.MatrixLinear.ConvexMeasureNs262BlocksMatrixLe220
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart15

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs140
open CoreArithmeticNs3666 ConvexMeasureNs406 ConvexMeasureNs2062

variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem convex_measure_le_lem_1604 (k : ℕ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).pull k = mvpoly_poly_eq_lem_20 := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, mvpoly_poly_eq_lem_20, F, ht, ite_true]
  · simp only [pull, mvpoly_poly_eq_lem_20, F, ht, ite_false, ite_self]
    rfl

theorem convex_measure_eq_lem_2280 (hx : x.Chain2) (k : ℕ) : (x.pull k).Chain2 := let ⟨_, h⟩ := hx.1; (disjoint_eq_lem_54 k hx h).1

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_eq_lem_318 (hx : x.Chain2) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_eq_lem_52 hx hx (tendsto_eq_lem_276 h)).sqrt
  simpa only [← h.combinatorics_graph_eq_lem, fun k => (disjoint_eq_lem_54 k hx h).2.combinatorics_graph_eq_lem.symm, Real.sqrt_sq (ConvexMeasureNs406.abs_iff_lem _)] using lim

theorem abs_sum_le_of_matrix_lem_18 {M : ConvexMeasureNs826.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v U) - ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v V)| ≤ ∑ i, convexMeasureDef_34 (U i) (V i) := by
  have det_eq_lem_278 : ∀ U V : κ → M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v U) - ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v V) ≤ ∑ i, convexMeasureDef_34 (U i) (V i) :=
    fun U V => (ConvexMeasureNs262.sum_le_of_matrix_lem_36 v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [convex_measure_le_lem_906]; exact le_add_of_nonneg_right (convex_measure_le_lem_3808 _ _))
  exact abs_sub_le_iff.2 ⟨det_eq_lem_278 U V, by simpa only [convex_measure_le_lem_2826] using det_eq_lem_278 V U⟩

variable (m : ConvexMeasureNs2058 matrixDef_658)

def tendstoDef_16 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_eq_lem_184 (hx : x.Chain2) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (tendstoDef_16 m x)) :=
  haveI := FilteredRingGrading.matrix_exists_of_lin_indep_lem (L := m.M.Sub Unit)
  (m.convex_measure_eq_lem_3622 hx).tendsto_limUnder

theorem convex_measure_ne_lem_134 : tendstoDef_16 m mvpoly_poly_eq_lem_20 = m.F mvpoly_poly_eq_lem_20 :=
  tendsto_nhds_unique (tendsto_eq_lem_184 m convex_measure_eq_lem_2768.zero) (by simpa only [convex_measure_le_lem_1604] using tendsto_const_nhds)

theorem convex_measure_ne_zero_lem_184 (hx : x.Chain2) (ne : x ≠ mvpoly_poly_eq_lem_20) (b : ℝ) : val ((tendstoDef_16 m x).step b) = IsAbsLePred54 x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.inf_place_abs_iff_lem.1 e)
  refine FilteredRingGrading.convex_measure_eq_of_cont_tendsto_lem_4 (L := m.M.Sub Unit) m.mass (tendsto_eq_lem_184 m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (cont_eq_lem_132 pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((cont_eq_lem_132 pos c).tendsto.comp
    ((tendsto_eq_lem_318 hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.convex_measure_eq_lem_6322 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (convex_measure_eq_lem_2280 hx k) c).symm

structure ConvexMeasureNs14 (y : ℕ → ConvexMeasureNs406 matrixDef_658) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : Prop where
  chain : x.Chain2
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (tendstoDef_16 m x))
  zero : x = mvpoly_poly_eq_lem_20 → ∀ k, y k = mvpoly_poly_eq_lem_20

theorem tendsto_eq_lem_200 (hx : x.Chain2) : ConvexMeasureNs14 m (fun k => x.pull k) x :=
  ⟨hx, tendsto_eq_lem_184 m hx, fun e k => e ▸ convex_measure_le_lem_1604 k⟩

variable {m} in
theorem ConvexMeasureNs14.tendsto_eq_lem_616 {y : ℕ → ConvexMeasureNs406 matrixDef_658} (h : ConvexMeasureNs14 m y x) (b : ℝ) :
    Tendsto (fun k => convexMeasureDef_34 ((m.F (y k)).step b) ((tendstoDef_16 m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = ConvexMeasureNs406.mvpoly_poly_eq_lem_20
  · simpa only [h.zero e, e, convex_measure_ne_lem_134, convex_measure_eq_zero_lem_548] using tendsto_const_nhds
  refine FilteredRingGrading.tendsto_eq_of_cont_lem_8 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [convex_measure_ne_zero_lem_184 m h.chain e]
  exact (cont_eq_lem_132 (fun n => e (h.chain.1.inf_place_abs_iff_lem.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem convex_measure_eq_lem_452 {κ : Type} [Finite κ] {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).Chain2)
    {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : ConvexMeasureNs1526 g) : ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658),
      (∀ k, ConvexMeasureNs1526 (h k)) ∧ ∀ i, ConvexMeasureNs14 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := CoreArithmeticStruct82 x fun i => (hx i).1
  obtain ⟨h, core_arithmetic_eq_lem_22754, lim⟩ := m.tendsto_eq_lem_544 (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => convex_measure_eq_lem_2768.move (hx i) ⟨I, hI⟩
  refine ⟨h, core_arithmetic_eq_lem_22754, fun i => ⟨chain i, (tendsto_eq_lem_184 m (chain i)).congr_dist
    (lim _ (hx i) ((on i).convex_measure_eq_lem_60 Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
    rw [← (hx i).1.inf_place_abs_iff_lem, ← (hx i).1.combinatorics_graph_eq_lem_2400 ⟨I, hI⟩, (chain i).1.inf_place_abs_iff_lem, e]
  rw [this, convex_measure_le_lem_1604, combinatorics_graph_eq_lem_5764]

theorem tendsto_eq_of_matrix_lem_18 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16}
    {y : κ → ℕ → ConvexMeasureNs406 matrixDef_658} (h : ∀ i, ConvexMeasureNs14 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => abs_sum_le_of_matrix_lem_18 v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_eq_lem_616 (a i)

theorem convex_measure_eq_of_matrix_lem_142 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (hx : ∀ i, (x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m (x i)).step (a i)) := by
  obtain ⟨h, core_arithmetic_eq_lem_22754, approx⟩ := convex_measure_eq_lem_452 m hx hg
  exact tendsto_nhds_unique ((tendsto_eq_of_matrix_lem_18 m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => convex_measure_eq_lem_2280 (hx i) k) (core_arithmetic_eq_lem_22754 k))
    (tendsto_eq_of_matrix_lem_18 m v (fun i => tendsto_eq_lem_200 m (hx i)) a)

theorem tendsto_eq_lem_80 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.Chain2} × ℝ) ι) :
    Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (M := m.M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.Chain2 fun x => m.F (x.pull k)))) atTop
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := m.M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.Chain2 (tendstoDef_16 m))))) := by
  obtain ⟨l, IsSumZmodLePred8⟩ := w.convex_measure_exists_lem.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_le_lem_772 (L := m.M.Sub ι) _ _).trans (IsSumZmodLePred8 _ _ _)) ?_)
  simpa [convexMeasureDef_612] using tendsto_list_sum l fun a _ => (tendsto_eq_lem_200 m a.1.2).tendsto_eq_lem_616 a.2

theorem convex_measure_eq_lem_3376 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x x' : ConvexMeasureNs406 N}
    (hc : CombinatoricsGraphNs962 I x x') : x.norm ^ 2 = integralDef_18 I x x ∧ x.norm * (integralDef_18 I x x' / x.norm) = integralDef_18 I x x' ∧
      (integralDef_18 I x x' / x.norm) ^ 2 + √(integralDef_18 I x' x' - (integralDef_18 I x x' / x.norm) ^ 2) ^ 2 = integralDef_18 I x' x' := by
  have root : √(integralDef_18 I x x) = x.norm := by rw [← hc.1.combinatorics_graph_eq_lem, Real.sqrt_sq x.abs_iff_lem]
  exact root ▸ convex_measure_eq_lem_3848 (hc.1.combinatorics_graph_eq_lem ▸ sq_nonneg _) (hc.2.1.combinatorics_graph_eq_lem ▸ sq_nonneg _) (combinatorics_graph_le_lem_2886 hc.1 hc.2.1)

theorem tendsto_eq_lem_72 (hx : x.Chain2) (hx' : x'.Chain2) (hc : CombinatoricsGraphNs962 I x x') :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (integralDef_18 I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(convex_measure_eq_lem_2280 hx k).1.inf_place_abs_iff_lem, hx.1.inf_place_abs_iff_lem.1 e, convex_measure_le_lem_1604]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_eq_lem_52 hx hx' hc).div (tendsto_eq_lem_318 hx) e

theorem convex_measure_eq_lem_2912 : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 (tendstoDef_16 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, FilteredRingGrading.complex_analytic_eq_lem_698 (m.F (x.pull k)) (m.F (x'.pull k)) = convexMeasureDef_62 _ _ _ := fun k =>
    have h := convex_measure_eq_lem_3376 (convex_measure_prop_lem_1460 k hx hx' hc)
    FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => (convex_measure_eq_lem_5330 _ _ _ a b).trans (m.normal _ _ _ (convex_measure_eq_lem_2280 hx k)
      (convex_measure_eq_lem_2280 hx' k) (convex_measure_prop_lem_1460 k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := convex_measure_eq_lem_3376 hc
  rw [← convex_measure_eq_lem_5330, convex_measure_eq_lem_5200 (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.tendsto_eq_lem_66]
  congr 1
  refine convex_measure_eq_of_cont_tendsto_lem (l := atTop) (fun k => FilteredRingGrading.complex_analytic_eq_lem_698 (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_eq_lem_80 m ((ConvexMeasureNs1716.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [ConvexMeasureNs1716.eval, convexMeasureDef_612] at word
    simp only [FilteredRingGrading.tendsto_eq_lem_66]
    exact word
  · have h_eq_hyp_8868 := tendsto_eq_lem_72 hx hx' hc
    simp only [law]
    exact tendsto_integral_eq_of_cont_lem_2 (tendsto_eq_lem_318 hx) h_eq_hyp_8868
      ((tendsto_eq_lem_52 hx' hx' (tendsto_eq_lem_276 hc.2.1)).sub (h_eq_hyp_8868.pow 2)).sqrt hf bound

theorem convex_measure_eq_of_disjoint_lem_6 (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.Chain2) (hx' : x'.Chain2) (on : x.ConvexMeasureNs1992 I)
    (val_fld_6358 : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : tendstoDef_16 m (x.add x') = tendstoDef_16 m x ⊞₂ tendstoDef_16 m x' := by
  refine tendsto_nhds_unique (tendsto_eq_lem_184 m (convex_measure_eq_lem_2768.add hx hx' on val_fld_6358 hd))
    (((convex_measure_le_of_cont_lem_2.tendsto _).comp ((tendsto_eq_lem_184 m hx).prodMk_nhds (tendsto_eq_lem_184 m hx'))).congr fun k => ?_)
  rw [polynomial_rings_eq_lem_2016]
  exact (m.add _ _ _ _ (convex_measure_eq_lem_2280 hx k) (convex_measure_eq_lem_2280 hx' k) (disjoint_eq_lem_54 k hx on).2 (disjoint_eq_lem_54 k hx' val_fld_6358).2
    (disjoint_eq_lem_18 k hd k)).symm

theorem convex_measure_eq_lem_6060 : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 (tendstoDef_16 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := convex_measure_mem_lem_282 hS
  obtain ⟨w', rfl, val_fld_6358⟩ := convex_measure_mem_lem_282 hT
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := w.submodule_abs_exists_lem_40 w'
  have step : ∀ k {A : Finset CombinatoricsGraphNs16} (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.Chain2 → x.ConvexMeasureNs1992 A →
      (m.F (x.pull k)).step a ∈ convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k A) :=
    fun k _ x a hx hA => ⟨_, a, convex_measure_eq_lem_2280 hx k, (disjoint_eq_lem_54 k hx hA).2, rfl⟩
  have lim := tendsto_eq_lem_80 m v
  rw [core_arithmetic_eq_lem_15176 m.M.toCoreArithmeticNs170] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_eq_lem_80 m w).mul (tendsto_eq_lem_80 m w'))
  rw [core_arithmetic_eq_lem_15176 m.M.toCoreArithmeticNs170]
  exact m.prod _ _ (disjoint_eq_lem_18 k hd k) _ _ (on _ _ _ (step k)) (val_fld_6358 _ _ _ (step k))

end PlacedTensorLiouville.ConvexMeasureNs140
