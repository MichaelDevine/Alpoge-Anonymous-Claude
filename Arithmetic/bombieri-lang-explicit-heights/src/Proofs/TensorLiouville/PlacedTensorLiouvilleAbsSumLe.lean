module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSumConvexMeasureEq
import Proofs.CoreArithmetic.CombinatoricsGraphSwapNsCoreArithmeticNe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CombinatoricsGraphSwapNs4
set_option warn.classDefReducibility false
universe u

section IsConvexMeasureLePred20
variable (P : ConvexMeasureNs1644) {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (β : κ → ℝ)
include hf core_arithmetic_eq_lem_15176

private theorem abs_sum_le_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {a b : κ → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (ha : ∀ i, (a i).ConvexMeasureNs1992 I) (hb : ∀ i, (b i).ConvexMeasureNs1992 I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).CombinatoricsGraphNs34 := fun i => ⟨I, ha i⟩
  have h_eq_hyp_2238 : ∀ i, ((a i).add (b i)).CombinatoricsGraphNs34 := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, convex_measure_le_lem_3588, (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.combinatorics_graph_le_lem_32 convex_measure_eq_lem_7592 P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨h_eq_hyp_2238, core_arithmetic_eq_lem_15176⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_7592 P.model (h_eq_hyp_2238 i) (plus i)
  · refine (hf.combinatorics_graph_le_lem_32 convex_measure_eq_lem_7592 P.model ⟨v, a, β⟩ _ ⟨plus, core_arithmetic_eq_lem_15176⟩ h_eq_hyp_2238).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_7592 P.model (plus i) (h_eq_hyp_2238 i)

private theorem abs_eq_of_inj_lem {m : ℕ} {I : Fin m → Finset CombinatoricsGraphNs16} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : AbelianHeightsStateNs I A) (𝓖 : AbelianHeightsStateNs I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ i j, (x i j).ConvexMeasureNs1992 (I j))
    (total : ∀ i, (𝓕.MatrixLinearNs98 𝓕.s (x i)).norm = (𝓖.MatrixLinearNs98 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.MatrixLinearNs98 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.MatrixLinearNs98 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.MatrixLinearNs98 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, core_arithmetic_eq_lem_22754, hg⟩ := 𝓕.combinatorics_graph_eq_of_disjoint_lem_38 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.disjoint_eq_lem_48 (hx i) ht
  have val_fld_6358 := fun i => 𝓖.disjoint_eq_lem_48 (hx i) mem
  have off := fun i => 𝓕.disjoint_eq_lem_48 (hx i) (Finset.sdiff_subset (t := t))
  have h_ne_zero_hyp_1162 := fun i => 𝓖.disjoint_eq_lem_48 (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.MatrixLinearNs98 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.MatrixLinearNs98 t (x i), β⟩ := by
    simpa only [WittSubspaceNs1120.convexMeasureDef_724, fun i => hg (x i) (hx i)] using
      hf.witt_subspace_eq_of_mvpoly_poly_lem_350.move ⟨v, fun i => 𝓕.MatrixLinearNs98 t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, core_arithmetic_eq_lem_15176⟩ core_arithmetic_eq_lem_22754
  have IsCombinatoricsGraphLtPred14 : ∀ i, (𝓖.MatrixLinearNs98 (𝓖.s \ t.image e) (x i)).norm = (𝓕.MatrixLinearNs98 (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.combinatorics_graph_eq_lem_1184 ht, 𝓖.combinatorics_graph_eq_lem_1184 mem] at sq
    rw [ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem (on i) (off i) (𝓕.inj_disjoint_exists_lem ht),
      ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem (val_fld_6358 i) (h_ne_zero_hyp_1162 i) (𝓖.inj_disjoint_exists_lem mem), ← hg (x i) (hx i),
      ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨_, on i⟩ core_arithmetic_eq_lem_22754, add_right_inj] at sq
    exact (sq_eq_sq₀ (ConvexMeasureNs406.abs_iff_lem _) (ConvexMeasureNs406.abs_iff_lem _)).1 sq.symm
  have left := abs_sum_le_of_disjoint_lem P hf core_arithmetic_eq_lem_15176 β (𝓕.inj_disjoint_exists_lem ht) on off
  have right := abs_sum_le_of_disjoint_lem P hf core_arithmetic_eq_lem_15176 β (𝓖.inj_disjoint_exists_lem mem) val_fld_6358 h_ne_zero_hyp_1162
  simp only [← 𝓕.combinatorics_graph_eq_lem_1184 ht, ← 𝓖.combinatorics_graph_eq_lem_1184 mem, matched, IsCombinatoricsGraphLtPred14] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.MatrixLinearNs98 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.MatrixLinearNs98 t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.MatrixLinearNs98 𝓖.s (x i), β⟩)]

omit hf core_arithmetic_eq_lem_15176 in
private theorem sum_le_lem_70 {m : ℕ} {W : ConvexMeasureNs1854} (c : ConvexMeasureNs2000 m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) :
    ((power_2 W c).MatrixLinearNs98 ((power_2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have IsCombinatoricsGraphLtPred14 : ((power_2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [power_2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power_2 W c).sum_mem_lem_1884 hx Finset.sdiff_subset, IsCombinatoricsGraphLtPred14, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power_2, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem abs_sum_le_lem_112 {m : ℕ} {W : ConvexMeasureNs1854} (c : ConvexMeasureNs2000 m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, InjSumStruct W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hx : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    |f ⟨v, fun i => W.MatrixLinearNs98 (c.pow (x i)), β⟩ - f ⟨v, fun i => W.MatrixLinearNs98 (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := abs_eq_of_inj_lem P hf core_arithmetic_eq_lem_15176 β (power_2 W c) (polynomialRingsDef_20 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [combinatorics_graph_eq_lem_3430 W c (hx _), combinatorics_graph_eq_lem_4180 W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact sum_le_lem_70 c hδ (fun j => (h j).IsCombinatoricsGraphLtPred14) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← combinatorics_graph_eq_lem_3430 W c (hx i), ← combinatorics_graph_eq_lem_4180 W c (hx i), W.combinatorics_graph_eq_lem_434 (c.convex_measure_eq_lem_7032 (hx i)).1,
      W.combinatorics_graph_eq_lem_434 (c.convex_measure_eq_lem_7032 (hx i)).2, c.core_arithmetic_eq_lem_204 (hx i)]
end IsConvexMeasureLePred20

private theorem tensor_liouville_prop_of_tendsto_lem_12 (P : ConvexMeasureNs1644) {f f' : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ),
      s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 → Tendsto (fun i => f (s.convexMeasureDef_724 (abs_sum_exists_of_deg_lem i).MatrixLinearNs98)) l (𝓝 (f' s))) : IsMatrixEqPred24 f' := by
  intro m c ρ κ _ _ _ v x β core_arithmetic_eq_lem_15176 hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.convex_measure_eq_lem_7032 (hx i)).1, core_arithmetic_eq_lem_15176⟩).sub
    (lim ⟨v, fun i => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)), β⟩ ⟨fun i => (c.convex_measure_eq_lem_7032 (hx i)).2, core_arithmetic_eq_lem_15176⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => core_arithmetic_eventually_lem_26 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => abs_sum_le_lem_112 P hf core_arithmetic_eq_lem_15176 β c hδ.le h hx
  have h_eq_hyp_2788 : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h_eq_hyp_2788 (eventually_mem_nhdsWithin.mono small)))

theorem prime_le_lem_26 : ∃ W : ℕ → ConvexMeasureNs1854, ConvexMeasureNs1854.ConvexMeasureNs1206 W ∧ ∀ (P : ConvexMeasureNs1644) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.ConvexMeasureNs2198 W 𝒰 J Δ → IsMatrixEqPred24 J ∧ ∀ ℓ, ℓ.Prime → IsMatrixEqPred24 (Δ ℓ) :=
  ⟨abs_sum_exists_of_deg_lem, core_arithmetic_le_lem_1666, fun P _ _ _ h𝒰 lim => ⟨tensor_liouville_prop_of_tendsto_lem_12 P P.model.sum_eq_lem_44 h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => tensor_liouville_prop_of_tendsto_lem_12 P (P.model.convex_measure_eq_of_prime_lem_4 hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end PlacedTensorLiouville
