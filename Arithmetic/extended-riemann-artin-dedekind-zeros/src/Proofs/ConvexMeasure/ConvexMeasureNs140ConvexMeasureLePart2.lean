module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDisjointEq54Part2
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132Part2
import Proofs.MatrixLinear.ConvexMeasureNs262BlocksMatrixLe220Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart76
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart48

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs140
open CoreArithmeticNs3666 ConvexMeasureNs406 ConvexMeasureNs2062

variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem convex_measure_le_lem_1604 (k : ℕ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).pull k = mvpoly_poly_eq_lem_20 := by
  funext t
  simp only [ConvexMeasureNs406.pull, ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F]
  split_ifs
  · rfl
  all_goals exact Setoid.ext fun _ _ => by simp [Setoid.comap_rel]

theorem convex_measure_eq_lem_2280 (hx : x.Chain2) (k : ℕ) : (x.pull k).Chain2 :=
  (disjoint_eq_lem_54 k hx hx.1.choose_spec).1

private theorem convex_measure_prop_lem_1412 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {y : ConvexMeasureNs406 N}
    (h : y.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I y y := by
  simpa only [h.val_eq_zero_of_mvpoly_poly_lem] using (h.combinatorics_graph_prop_lem_1030 le_rfl le_rfl).1

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs962 I x x := convex_measure_prop_lem_1412 h

theorem tendsto_eq_lem_318 (hx : x.Chain2) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, hI⟩ := hx.1
  have lim := (tendsto_eq_lem_52 hx hx (tendsto_eq_lem_276 hI)).sqrt
  rw [← hI.combinatorics_graph_eq_lem, Real.sqrt_sq (ConvexMeasureNs406.abs_iff_lem x)] at lim
  refine lim.congr fun k => ?_
  rw [← (disjoint_eq_lem_54 k hx hI).2.combinatorics_graph_eq_lem, Real.sqrt_sq (ConvexMeasureNs406.abs_iff_lem _)]

theorem abs_sum_le_of_matrix_lem_18 {M : ConvexMeasureNs826.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v U) - ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v V)| ≤ ∑ i,
        convexMeasureDef_34 (U i) (V i) := by
  have h1 := ConvexMeasureNs262.sum_le_of_matrix_lem_36 v U V
  have h2 := ConvexMeasureNs262.sum_le_of_matrix_lem_36 v V U
  have s : ∑ i, convexMeasureDef_34 (U i) (V i) = ∑ i, ConvexMeasureNs2062.rel (U i) (V i) + ∑ i, ConvexMeasureNs2062.rel (V i) (U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => convex_measure_le_lem_906 _ _
  have n1 : 0 ≤ ∑ i, ConvexMeasureNs2062.rel (U i) (V i) := Finset.sum_nonneg fun i _ => convex_measure_le_lem_3808 _ _
  have polynomial_rings_not_lem_24 : 0 ≤ ∑ i, ConvexMeasureNs2062.rel (V i) (U i) := Finset.sum_nonneg fun i _ => convex_measure_le_lem_3808 _ _
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable (m : ConvexMeasureNs2058 matrixDef_658)

def tendstoDef_16 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_eq_lem_184 (hx : x.Chain2) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (tendstoDef_16 m x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (m.convex_measure_eq_lem_3622 hx))

theorem convex_measure_ne_lem_134 : tendstoDef_16 m mvpoly_poly_eq_lem_20 = m.F mvpoly_poly_eq_lem_20 := by
  simp only [tendstoDef_16, convex_measure_le_lem_1604]
  exact tendsto_const_nhds.limUnder_eq

private theorem convex_measure_eq_lem_6936 {y : ConvexMeasureNs406 matrixDef_658} (hy : y.Chain2) (b : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((m.F y).step b) = IsAbsLePred54 y.norm b := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hy.1
  have h := m.normal J y y hy hy (convex_measure_prop_lem_1412 matrix_eq_zero_lem_168) y.norm y.norm 0 matrix_eq_zero_lem_168.combinatorics_graph_eq_lem
    (by rw [← sq, matrix_eq_zero_lem_168.combinatorics_graph_eq_lem]) (by rw [matrix_eq_zero_lem_168.combinatorics_graph_eq_lem]; ring) b b
  rw [inf_idem] at h
  rw [h, IsAbsLePred114, IsAbsLePred54]
  have e : {z : ℝ × ℝ | b ≤ y.norm * z.1 ∧ b ≤ y.norm * z.1 + 0 * z.2} =
      {z : ℝ | b ≤ y.norm * z} ×ˢ Set.univ := by
    ext z
    simp
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem convex_measure_ne_zero_lem_184 (hx : x.Chain2) (ne : x ≠ mvpoly_poly_eq_lem_20) (b : ℝ) : val ((tendstoDef_16 m x).step b) =
    IsAbsLePred54 x.norm b := by
  have hm : mass_2 (m.M.Sub Unit) = 1 := m.mass
  have hd : x.norm ≠ 0 := fun h => ne ((hx.1.inf_place_abs_iff_lem).1 h)
  refine FilteredRingGrading.convex_measure_eq_of_cont_tendsto_lem_4 hm (tendsto_eq_lem_184 m hx) ?_ (fun c => ?_) b
  · exact continuous_iff_continuousAt.2 fun c =>
      (cont_eq_lem_132 hd c).comp (continuousAt_const.prodMk continuousAt_id)
  · have := (cont_eq_lem_132 hd c).tendsto.comp
      ((tendsto_eq_lem_318 hx).prodMk_nhds tendsto_const_nhds)
    exact this.congr fun k => (convex_measure_eq_lem_6936 m (convex_measure_eq_lem_2280 hx k) c).symm

structure ConvexMeasureNs14 (y : ℕ → ConvexMeasureNs406 matrixDef_658) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : Prop where
  chain : x.Chain2
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (tendstoDef_16 m x))
  zero : x = mvpoly_poly_eq_lem_20 → ∀ k, y k = mvpoly_poly_eq_lem_20

theorem tendsto_eq_lem_200 (hx : x.Chain2) : ConvexMeasureNs14 m (fun k => x.pull k) x :=
  ⟨hx, tendsto_eq_lem_184 m hx, fun h k => by rw [h, convex_measure_le_lem_1604]⟩

variable {m} in
theorem ConvexMeasureNs14.tendsto_eq_lem_616 {y : ℕ → ConvexMeasureNs406 matrixDef_658} (h : ConvexMeasureNs14 m y x) (b : ℝ) :
    Tendsto (fun k => convexMeasureDef_34 ((m.F (y k)).step b) ((tendstoDef_16 m x).step b)) atTop (𝓝 0) := by
  by_cases hz : x = ConvexMeasureNs406.mvpoly_poly_eq_lem_20
  · subst hz
    simp only [h.zero rfl, convex_measure_ne_lem_134, convex_measure_eq_zero_lem_548, tendsto_const_nhds]
  have hd : x.norm ≠ 0 := fun e => hz ((h.chain.1.inf_place_abs_iff_lem).1 e)
  have hm : mass_2 (m.M.Sub Unit) = 1 := m.mass
  refine FilteredRingGrading.tendsto_eq_of_cont_lem_8 hm h.tendsto ?_
  have e : (fun c => val ((tendstoDef_16 m x).step c)) = fun c => IsAbsLePred54 x.norm c :=
    funext (convex_measure_ne_zero_lem_184 m h.chain hz)
  rw [e]
  exact (cont_eq_lem_132 hd b).comp (continuousAt_const.prodMk continuousAt_id)

theorem convex_measure_eq_lem_452 {κ : Type} [Finite κ] {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i, (x i).Chain2)
    {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : ConvexMeasureNs1526 g) : ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658),
      (∀ k, ConvexMeasureNs1526 (h k)) ∧ ∀ i,
          ConvexMeasureNs14 m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I, hI⟩ := CoreArithmeticStruct82 x fun i => (hx i).1
  obtain ⟨h, hh, lim⟩ := m.tendsto_eq_lem_544 (hI₀.mono (Finset.subset_union_left (s₂ := I)))
  refine ⟨h, hh, fun i => ?_⟩
  have hxg : ((x i).move g).Chain2 := convex_measure_eq_lem_2768.move (hx i) ⟨I₀, hI₀⟩
  refine ⟨hxg, (tendsto_eq_lem_184 m hxg).congr_dist
      (lim (x i) (hx i) ((hI i).convex_measure_eq_lem_60 Finset.subset_union_right)), ?_⟩
  intro e k
  have : x i = mvpoly_poly_eq_lem_20 := ((hx i).1.inf_place_abs_iff_lem).1 (by
    rw [← (hx i).1.combinatorics_graph_eq_lem_2400 ⟨I₀, hI₀⟩, e, abs_eq_zero_lem_434])
  simp only [this, convex_measure_le_lem_1604, combinatorics_graph_eq_lem_5764]

theorem tendsto_eq_of_matrix_lem_18 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    {x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16}
    {y : κ → ℕ → ConvexMeasureNs406 matrixDef_658} (h : ∀ i, ConvexMeasureNs14 m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m (x i)).step (a i)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_eq_lem_616 (a i)
  rw [Finset.sum_const_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le
    (abs_sum_le_of_matrix_lem_18 v _ _)) lim

theorem convex_measure_eq_of_matrix_lem_142 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → ConvexMeasureNs406 CombinatoricsGraphNs16)
    (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (hx : ∀ i, (x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (tendstoDef_16 m (x i)).step (a i)) := by
  obtain ⟨h, hh, ap⟩ := convex_measure_eq_lem_452 m hx hg
  refine tendsto_nhds_unique (tendsto_eq_of_matrix_lem_18 m v ap a) ?_
  refine (tendsto_eq_of_matrix_lem_18 m v (fun i => tendsto_eq_lem_200 m (hx i)) a).congr fun k => ?_
  exact (m.move v (fun i => (x i).pull k) a (h k) (fun i => convex_measure_eq_lem_2280 (hx i) k) (hh k)).symm

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (A A' B B' : L) :
    convexMeasureDef_34 (A ⊓ B) (A' ⊓ B') ≤ convexMeasureDef_34 A A' + convexMeasureDef_34 B B' := by
  have e : convexMeasureDef_34 (A' ⊓ B) (A' ⊓ B') ≤ convexMeasureDef_34 B B' := by
    rw [inf_comm A', inf_comm A']
    exact mono_le_lem_122 _ _ _
  linarith [convex_measure_eq_zero_lem_780 (A ⊓ B) (A' ⊓ B) (A' ⊓ B'), mono_le_lem_122 A A' B]

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (A A' B B' : L) :
    convexMeasureDef_34 (A ⊔ B) (A' ⊔ B') ≤ convexMeasureDef_34 A A' + convexMeasureDef_34 B B' := by
  have e : convexMeasureDef_34 (A' ⊔ B) (A' ⊔ B') ≤ convexMeasureDef_34 B B' := by
    rw [sup_comm A', sup_comm A']
    exact convex_measure_le_lem_3904 _ _ _
  linarith [convex_measure_eq_zero_lem_780 (A ⊔ B) (A' ⊔ B) (A' ⊔ B'), convex_measure_le_lem_3904 A A' B]

private theorem abs_le_lem_772 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (A B : L) : |val A - val B| ≤
    convexMeasureDef_34 A B := by
  rw [abs_sub_le_iff, convexMeasureDef_34]
  constructor <;> linarith [convex_measure_le_lem_2072 (le_sup_left : A ≤ A ⊔ B), convex_measure_le_lem_2072 (le_sup_right : B ≤ A ⊔ B),
    convex_measure_le_lem_2072 (inf_le_left : A ⊓ B ≤ A), convex_measure_le_lem_2072 (inf_le_right : A ⊓ B ≤ B)]

private theorem tendsto_prop_lem_42 {f g h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (le : ∀ k, f k ≤ g k + h k)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have lim := hg.add hh
  rw [add_zero] at lim
  exact squeeze_zero hf le lim

private theorem tendsto_eq_lem_92 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.Chain2} × ℝ) ι) :
    Tendsto (fun k => convexMeasureDef_34 (w.eval (M := m.M.toCoreArithmeticNs170) (convexMeasureDef_612 ConvexMeasureNs406.Chain2 fun x => m.F (x.pull k)))
      (w.eval (convexMeasureDef_612 ConvexMeasureNs406.Chain2 (tendstoDef_16 m)))) atTop (𝓝 0) := by
  induction w with
  | gen p => exact (tendsto_eq_lem_200 m p.1.2).tendsto_eq_lem_616 p.2
  | bot ι => simp only [ConvexMeasureNs1716.eval, convex_measure_eq_zero_lem_548, tendsto_const_nhds]
  | inf w w' ih ih' =>
    exact tendsto_prop_lem_42 (fun _ => convex_measure_le_lem_3026 _ _) (fun _ => core_arithmetic_le_lem_4044 _ _ _ _) ih ih'
  | sup w w' ih ih' =>
    exact tendsto_prop_lem_42 (fun _ => convex_measure_le_lem_3026 _ _) (fun _ => core_arithmetic_le_lem_4666 _ _ _ _) ih ih'
  | map t w ih => exact squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun _ => ConvexMeasureNs826.matrix_le_lem_242 t _ _) ih
  | comap t w ih => exact squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) (fun _ => ConvexMeasureNs826.convex_measure_le_of_matrix_lem_14 t _ _) ih

theorem tendsto_eq_lem_80 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.Chain2} × ℝ) ι) :
    Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (M := m.M)
        (w.eval (convexMeasureDef_612 ConvexMeasureNs406.Chain2 fun x => m.F (x.pull k)))) atTop
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := m.M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.Chain2 (tendstoDef_16 m))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq _ _).trans_le (by
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.convex_measure_eq_lem_1920]; exact abs_le_lem_772 _ _)) (tendsto_eq_lem_92 m w)

theorem convex_measure_eq_lem_3376 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x x' : ConvexMeasureNs406 N}
    (hc : CombinatoricsGraphNs962 I x x') : x.norm ^ 2 = integralDef_18 I x x ∧ x.norm * (integralDef_18 I x x' / x.norm) =
        integralDef_18 I x x' ∧
      (integralDef_18 I x x' / x.norm) ^ 2 + √(integralDef_18 I x' x' - (integralDef_18 I x x' / x.norm) ^ 2) ^ 2 =
          integralDef_18 I x' x' := by
  have hA := hc.1.combinatorics_graph_eq_lem
  have hC := hc.2.1.combinatorics_graph_eq_lem
  rw [← Real.sqrt_sq (ConvexMeasureNs406.abs_iff_lem x), hA]
  exact convex_measure_eq_lem_3848 (hA ▸ sq_nonneg _) (hC ▸ sq_nonneg _) (combinatorics_graph_le_lem_2886 hc.1 hc.2.1)

theorem tendsto_eq_lem_72 (hx : x.Chain2) (hx' : x'.Chain2) (hc : CombinatoricsGraphNs962 I x x') :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (integralDef_18 I x x' / x.norm)) := by
  by_cases h0 : x.norm = 0
  · obtain rfl : x = mvpoly_poly_eq_lem_20 := (hx.1.inf_place_abs_iff_lem).1 h0
    simp only [convex_measure_le_lem_1604, abs_eq_zero_lem_434, div_zero]
    exact tendsto_const_nhds
  · exact (tendsto_eq_lem_52 hx hx' hc).div (tendsto_eq_lem_318 hx) h0

private theorem tendsto_eq_lem_28 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] {U V : ℕ → L} {U' V' : L}
    (hU : Tendsto (fun k => convexMeasureDef_34 (U k) U') atTop (𝓝 0))
        (hV : Tendsto (fun k => convexMeasureDef_34 (V k) V') atTop (𝓝 0)) :
    Tendsto (fun k => val (U k ⊓ V k)) atTop (𝓝 (val (U' ⊓ V'))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_prop_lem_42 (fun _ => dist_nonneg)
    (fun k => ((Real.dist_eq _ _).trans_le (abs_le_lem_772 _ _)).trans
        (core_arithmetic_le_lem_4044 _ _ _ _)) hU hV

theorem convex_measure_eq_lem_2912 : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 (tendstoDef_16 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨c₁, c₂, c₃⟩ := convex_measure_eq_lem_3376 hc
  rw [← convex_measure_eq_lem_5330, convex_measure_eq_lem_5200 (hp.trans c₁.symm) (hq.trans c₂.symm)
      (hr.trans c₃.symm)]
  have corner : ∀ k a b, val ((m.F (x.pull k)).step a ⊓ (m.F (x'.pull k)).step b) =
      IsAbsLePred114 (x.pull k).norm (integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k)
          / (x.pull k).norm)
        √(integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x'.pull k) (x'.pull k) -
          (integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k) / (x.pull k).norm) ^ 2) a b :=
              fun k a b => by
    have hk := convex_measure_prop_lem_1460 k hx hx' hc
    obtain ⟨d₁, d₂, d₃⟩ := convex_measure_eq_lem_3376 hk
    exact m.normal _ _ _ (convex_measure_eq_lem_2280 hx k) (convex_measure_eq_lem_2280 hx' k) hk _ _ _ d₁ d₂ d₃ a b
  have hq' := tendsto_eq_lem_72 hx hx' hc
  have hr' := ((tendsto_eq_lem_52 hx' hx' (tendsto_eq_lem_276 hc.2.1)).sub (hq'.pow 2)).sqrt
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 (tendstoDef_16 m x) (tendstoDef_16 m x') = convexMeasureDef_62 x.norm (integralDef_18 I x x' / x.norm)
      √(integralDef_18 I x' x' - (integralDef_18 I x x' / x.norm) ^ 2) := by
    refine convex_measure_eq_of_cont_tendsto_lem (fun k => convexMeasureDef_62 _ _ _) (fun a b => ?_)
      (fun f hf IsMvpolyPolyCardExistsPred10 => tendsto_integral_eq_of_cont_lem_2 (tendsto_eq_lem_318 hx) hq' hr' hf IsMvpolyPolyCardExistsPred10)
    simp only [FilteredRingGrading.tendsto_eq_lem_66, convex_measure_eq_lem_5330, ← corner]
    exact tendsto_eq_lem_28 ((tendsto_eq_lem_200 m hx).tendsto_eq_lem_616 a) ((tendsto_eq_lem_200 m hx').tendsto_eq_lem_616 b)
  rw [← law, FilteredRingGrading.tendsto_eq_lem_66]
  rfl

theorem convex_measure_eq_of_disjoint_lem_6 (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.Chain2) (hx' : x'.Chain2)
    (on : x.ConvexMeasureNs1992 I)
    (val_fld_6358 : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : tendstoDef_16 m (x.add x') = tendstoDef_16 m x ⊞₂ tendstoDef_16 m x' := by
  refine tendsto_nhds_unique (tendsto_eq_lem_184 m (convex_measure_eq_lem_2768.add hx hx' on val_fld_6358 hd)) ?_
  refine ((CoreArithmeticNs3666.convex_measure_le_of_cont_lem_2.tendsto _).comp
      ((tendsto_eq_lem_184 m hx).prodMk_nhds (tendsto_eq_lem_184 m hx'))).congr
    fun k => ?_
  obtain ⟨c, o⟩ := disjoint_eq_lem_54 k hx on
  obtain ⟨c', o'⟩ := disjoint_eq_lem_54 k hx' val_fld_6358
  rw [Function.comp_apply, polynomial_rings_eq_lem_2016, m.add _ _ _ _ c c' o o' (disjoint_eq_lem_18 k hd k)]

theorem convex_measure_eq_lem_6060 : ConvexMeasureNs808 ConvexMeasureNs406.Chain2 (tendstoDef_16 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := convex_measure_mem_lem_282 hS
  obtain ⟨w', rfl, hw'⟩ := convex_measure_mem_lem_282 hT
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs1716.submodule_abs_exists_lem_40.{0} w w'
  have lim := tendsto_eq_lem_80 m v
  simp only [core_arithmetic_eq_lem_15176] at lim
  refine tendsto_nhds_unique lim (((tendsto_eq_lem_80 m w).mul (tendsto_eq_lem_80 m w')).congr fun k => ?_)
  have steps : ∀ {J : Finset CombinatoricsGraphNs16} (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.Chain2 → x.ConvexMeasureNs1992 J →
      (m.F (x.pull k)).step a ∈ convexMeasureDef_138 ConvexMeasureNs406.Chain2 m.F (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k J) := fun x a hx on =>
    ⟨x.pull k, a, convex_measure_eq_lem_2280 hx k, (disjoint_eq_lem_54 k hx on).2, rfl⟩
  exact (m.prod _ _ (disjoint_eq_lem_18 k hd k) _ _ (hw m.M _ _ steps) (hw' m.M _ _ steps)).symm

end PlacedTensorLiouville.ConvexMeasureNs140
