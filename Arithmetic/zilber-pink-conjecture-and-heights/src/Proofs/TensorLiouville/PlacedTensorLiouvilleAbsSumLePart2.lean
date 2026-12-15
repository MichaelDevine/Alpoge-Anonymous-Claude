module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSumConvexMeasureEqPart2
import Proofs.CoreArithmetic.CombinatoricsGraphSwapNsCoreArithmeticNePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CombinatoricsGraphSwapNs4
set_option warn.classDefReducibility false
universe u

section IsConvexMeasureLePred20
variable (P : ConvexMeasureNs1644) {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (β : κ → ℝ)
include hf core_arithmetic_eq_lem_15176

private theorem abs_sum_le_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {a b : κ → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (ha : ∀ i, (a i).ConvexMeasureNs1992 I) (hb : ∀ i, (b i).ConvexMeasureNs1992 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).CombinatoricsGraphNs34 := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).CombinatoricsGraphNs34 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, CoreArithmeticNs3666.convex_measure_le_lem_3588,
      (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.combinatorics_graph_le_lem_32 convex_measure_eq_lem_7592 P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, core_arithmetic_eq_lem_15176⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.combinatorics_graph_le_lem_32 convex_measure_eq_lem_7592 P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, core_arithmetic_eq_lem_15176⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_7592 P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_7592 P.model (pa i) (pab i)).trans (key i).le
private theorem abs_eq_of_inj_lem {m : ℕ} {I : Fin m → Finset CombinatoricsGraphNs16} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : AbelianHeightsStateNs I A) (𝓖 : AbelianHeightsStateNs I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i j, (x i j).ConvexMeasureNs1992 (I j))
    (total : ∀ i, (𝓕.MatrixLinearNs98 𝓕.s (x i)).norm = (𝓖.MatrixLinearNs98 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.MatrixLinearNs98 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.MatrixLinearNs98 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.MatrixLinearNs98 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, core_arithmetic_eq_lem_22754, hg⟩ := 𝓕.combinatorics_graph_eq_of_disjoint_lem_38 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have coreArithmeticDef_1832 : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have polynomial_rings_eq_lem_3844 := abs_sum_le_of_disjoint_lem P hf core_arithmetic_eq_lem_15176 β (𝓕.inj_disjoint_exists_lem ht) (fun i => 𝓕.disjoint_eq_lem_48 (hx i) ht)
    fun i => 𝓕.disjoint_eq_lem_48 (hx i) sF
  have derivSumDef_2 := abs_sum_le_of_disjoint_lem P hf core_arithmetic_eq_lem_15176 β (𝓖.inj_disjoint_exists_lem mem) (fun i => 𝓖.disjoint_eq_lem_48 (hx i) mem)
    fun i => 𝓖.disjoint_eq_lem_48 (hx i) coreArithmeticDef_1832
  have mv : f ⟨v, fun i => 𝓖.MatrixLinearNs98 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.MatrixLinearNs98 t (x i), β⟩ := by
    rw [← hf.witt_subspace_eq_of_mvpoly_poly_lem_350.move ⟨v, fun i => 𝓕.MatrixLinearNs98 t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.disjoint_eq_lem_48 (hx i) ht⟩, core_arithmetic_eq_lem_15176⟩ core_arithmetic_eq_lem_22754]
    simp [WittSubspaceNs1120.convexMeasureDef_724, hg _ (hx _)]
  have nR : ∀ i, (𝓖.MatrixLinearNs98 (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.MatrixLinearNs98 (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem (𝓕.disjoint_eq_lem_48 (hx i) ht) (𝓕.disjoint_eq_lem_48 (hx i) sF) (𝓕.inj_disjoint_exists_lem ht)
    have a2 := ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem (𝓖.disjoint_eq_lem_48 (hx i) mem) (𝓖.disjoint_eq_lem_48 (hx i) coreArithmeticDef_1832) (𝓖.inj_disjoint_exists_lem mem)
    rw [← 𝓕.combinatorics_graph_eq_lem_1184 ht, total i] at a1
    rw [← 𝓖.combinatorics_graph_eq_lem_1184 mem, ← hg _ (hx i), ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨_, 𝓕.disjoint_eq_lem_48 (hx i) ht⟩ core_arithmetic_eq_lem_22754] at a2
    exact le_of_sq_le_sq (by linarith) (ConvexMeasureNs406.abs_iff_lem _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.combinatorics_graph_eq_lem_1184 ht (x i), funext fun i => 𝓖.combinatorics_graph_eq_lem_1184 mem (x i)]
  rw [abs_le] at polynomial_rings_eq_lem_3844 derivSumDef_2 ⊢
  constructor <;> linarith [polynomial_rings_eq_lem_3844.1, polynomial_rings_eq_lem_3844.2, derivSumDef_2.1, derivSumDef_2.2]
omit hf core_arithmetic_eq_lem_15176 in
private theorem sum_le_lem_70 {m : ℕ} {W : ConvexMeasureNs1854} (c : ConvexMeasureNs2000 m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hx : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) :
    ((power_2 W c).MatrixLinearNs98 ((power_2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (power_2 W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [power_2]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power_2 W c).sum_mem_lem_1884 hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power_2, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem abs_sum_le_lem_112 {m : ℕ} {W : ConvexMeasureNs1854} (c : ConvexMeasureNs2000 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, InjSumStruct W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hx : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    |f ⟨v, fun i => W.MatrixLinearNs98 (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.MatrixLinearNs98 (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => combinatorics_graph_eq_lem_3430 W c (hx i), funext fun i => combinatorics_graph_eq_lem_4180 W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (abs_eq_of_inj_lem P hf core_arithmetic_eq_lem_15176 β (power_2 W c) (polynomialRingsDef_20 W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [power_2] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [polynomialRingsDef_20] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← combinatorics_graph_eq_lem_3430 W c (hx i), ← combinatorics_graph_eq_lem_4180 W c (hx i), W.combinatorics_graph_eq_lem_434, c.convex_measure_eq_lem_7032 (hx i),
      c.core_arithmetic_eq_lem_204 (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    sum_le_lem_70 c hδ (fun j => (hA j).IsCombinatoricsGraphLtPred14) (hx i)) two_pos.le
end IsConvexMeasureLePred20

private theorem tensor_liouville_prop_of_tendsto_lem_12 (P : ConvexMeasureNs1644) {f f' : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ),
      s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 → Tendsto (fun i => f (s.convexMeasureDef_724 (abs_sum_exists_of_deg_lem i).MatrixLinearNs98)) l (𝓝 (f' s))) :
    IsMatrixEqPred24 f' := by
  intro m c ρ κ _ _ _ v x β core_arithmetic_eq_lem_15176 hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.convex_measure_eq_lem_7032 (hx i)).1, core_arithmetic_eq_lem_15176⟩).sub
    (lim ⟨v, fun i => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)), β⟩ ⟨fun i => (c.convex_measure_eq_lem_7032 (hx i)).2, core_arithmetic_eq_lem_15176⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    core_arithmetic_eventually_lem_26 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      abs_sum_le_lem_112 P hf core_arithmetic_eq_lem_15176 β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem prime_le_lem_26 : ∃ W : ℕ → ConvexMeasureNs1854, ConvexMeasureNs1854.ConvexMeasureNs1206 W ∧
    ∀ (P : ConvexMeasureNs1644) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.ConvexMeasureNs2198 W 𝒰 J Δ →
      IsMatrixEqPred24 J ∧ ∀ ℓ, ℓ.Prime → IsMatrixEqPred24 (Δ ℓ) := by
  exact ⟨abs_sum_exists_of_deg_lem, core_arithmetic_le_lem_1666, fun P 𝒰 J Δ hl h =>
    ⟨tensor_liouville_prop_of_tendsto_lem_12 P P.model.sum_eq_lem_44 hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      tensor_liouville_prop_of_tendsto_lem_12 P (P.model.convex_measure_eq_of_prime_lem_4 hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end PlacedTensorLiouville
