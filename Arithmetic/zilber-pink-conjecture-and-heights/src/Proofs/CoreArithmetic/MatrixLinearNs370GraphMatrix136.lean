module

public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_3964)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

section Graph

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

def matrixDef_136 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((y i).step (a i)))

theorem core_arithmetic_exists_of_matrix_lem_20 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → matrixDef_136 v (fun i => (z i).1) a = matrixDef_136 v (fun i => (z i).2) a) :
    ∃ (M₀ : ConvexMeasureNs826.{0} K) (φ : M₀.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (ψ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S),
      ∀ z ∈ R, ∃ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x = z.1 ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let complex_analytic_eq_lem_98 : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.convexMeasureDef_748 complex_analytic_eq_lem_98
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen complex_analytic_eq_lem_98).Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (φ.app ι A) = ConvexMeasureNs826.matrixLinearDef_900 A :=
    fun _ _ => ConvexMeasureNs826.convex_measure_iff_lem_228 M complex_analytic_eq_lem_98
  choose S hS using fun t : T => (ConvexMeasureNs826.convex_measure_iff_lem_78 M complex_analytic_eq_lem_98).2
    (ConvexMeasureNs826.convex_measure_exists_lem_152 M complex_analytic_eq_lem_98 (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen complex_analytic_eq_lem_98).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen complex_analytic_eq_lem_98).ConvexMeasureGenNs (Set.range U) ι = Set.univ := fun ι _ =>
    ConvexMeasureNs826.convex_measure_eq_lem_3176 fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have h_step_hyp_18170 : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, FilteredRingGrading.convex_measure_ne_zero_lem_168] using φ.matrix_linear_eq_lem_13016, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  have h_mem_hyp_2074 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))) =
        ConvexMeasureNs826.matrixLinearDef_900 (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))), ConvexMeasureNs826.convex_measure_eq_lem_2530]
    simp only [CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => h_step_hyp_18170 (a i)
  obtain ⟨ψ, h_step_hyp_29700, hψ⟩ := ConvexMeasureNs826.artin_galois_eq_lem_14 (M.gen complex_analytic_eq_lem_98) N U V rfl rfl hgen h_mem_hyp_2074
  refine ⟨M.gen complex_analytic_eq_lem_98, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := ConvexMeasureNs826.convex_measure_eq_lem_1350 φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, FilteredRingGrading.ext (funext fun a => (congrArg (ψ.app Unit) (ConvexMeasureNs826.inj_eq_lem_120 φ (hφ Unit)
    ((congrArg (FilteredRingGrading.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (h_step_hyp_29700 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem core_arithmetic_eq_of_prime_lem_124 {p : ℕ} [Fact p.Prime] {M₀ M N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (φ : M₀.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (ψ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ) (hψ) :
    ConvexMeasureNs372 (Set.range fun x => (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ hφ) (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 φ hφ c x) (ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨CoreArithmeticNs3666.box x y, Prod.ext (ConvexMeasureNs826.convex_measure_eq_lem_1150 φ hφ x y) (ConvexMeasureNs826.convex_measure_eq_lem_1150 ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).dist_eq, (ConvexMeasureNs826.convex_measure_eq_lem_3730 ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨zmodDef_6 p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [zmodDef_6, zmodDef_6, ← convex_measure_prop_lem_1358] <;>
      refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176 <;>
      rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

private theorem coeff_sum_eq_zero_lem {J : Type} [DecidableEq J] (s : Finset J) {x : J → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (hx : ∀ i ∈ s, x i = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) : ConvexMeasureNs406.core_arithmetic_prop_lem_8 s x = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  induction s using Finset.induction_on with
  | empty => exact ConvexMeasureNs406.convex_measure_eq_lem_6 x
  | insert j s hj ih => rw [ConvexMeasureNs406.convex_measure_eq_lem_114, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), ConvexMeasureNs406.convex_measure_eq_lem_310]

private theorem core_arithmetic_eq_lem_14 {J : Type} [DecidableEq J] (x : J → ConvexMeasureNs406 CombinatoricsGraphNs16) (l : List J)
    (hl : l.Nodup) : ConvexMeasureNs406.core_arithmetic_prop_lem_8 l.toFinset x = l.foldr (fun j y => (x j).add y) ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  induction l with
  | nil => exact ConvexMeasureNs406.convex_measure_eq_lem_6 x
  | cons j l ih => rw [List.toFinset_cons, ConvexMeasureNs406.convex_measure_eq_lem_114, ih hl.of_cons, List.foldr_cons]

private theorem core_arithmetic_eq_of_disjoint_lem_12 {J : Type} [DecidableEq J] (x : J → ConvexMeasureNs406 CombinatoricsGraphNs16) (A : J → Finset CombinatoricsGraphNs16)
    (hx : ∀ j, (x j).ConvexMeasureNs1992 (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) ConvexMeasureNs406.mvpoly_poly_eq_lem_20) =
      (l.map fun j => W.F (x j)).foldr CoreArithmeticNs3666.box 0 := by
  induction l with
  | nil => exact W.integral_ne_zero_lem_4
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have h_prod_mem_hyp_4 : (l.foldr (fun j y => (x j).add y) ConvexMeasureNs406.mvpoly_poly_eq_lem_20).ConvexMeasureNs1992 (l.toFinset.biUnion A) := by
      rw [← core_arithmetic_eq_lem_14 x l hl.of_cons]
      exact ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) h_prod_mem_hyp_4 hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem core_arithmetic_eq_of_disjoint_lem_4 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 CombinatoricsGraphNs16) (A : J → Finset CombinatoricsGraphNs16)
    (h : ∀ j, (x j).ConvexMeasureNs1992 (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s x) = core_arithmetic_prop_lem_1546 s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [core_arithmetic_eq_lem_14 x _ s.nodup_toList, core_arithmetic_eq_of_disjoint_lem_12 x A h hd _ s.nodup_toList]
  rfl

theorem sum_zmod_eq_lem {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ i ≠ j, x i = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) : ConvexMeasureNs406.core_arithmetic_prop_lem_8 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), ConvexMeasureNs406.convex_measure_eq_lem_114,
    coeff_sum_eq_zero_lem _ fun i hi => h i (Finset.ne_of_mem_erase hi), ConvexMeasureNs406.convex_measure_eq_lem_310]

theorem sqrt_eq_lem_2 {m : ℕ} (c : ConvexMeasureNs2000 m) (j : Fin m) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .mvpoly_poly_eq_lem_20) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun k => c.g j k • W.F x := by
  have deriv_coeff_nat_deg_le_lem_6 : c.pow (Function.update (fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) j x) =
      (ConvexMeasureNs406.core_arithmetic_prop_lem_8 Finset.univ fun k => x.move (c.g j k).1).tensorLiouvilleDef_6 (1 / √(c.q j : ℝ)) := by
    rw [ConvexMeasureNs2000.pow, ConvexMeasureNs406.abs_lt_lem_82, sum_zmod_eq_lem j fun i hi => ?_]
    · rw [Function.update_self, ConvexMeasureNs406.abs_lt_lem_82]
    · rw [Function.update_of_ne hi, ConvexMeasureNs406.abs_lt_lem_82]
      simp only [ConvexMeasureNs406.combinatorics_graph_eq_lem_5764]
      rw [coeff_sum_eq_zero_lem _ fun _ _ => rfl, ConvexMeasureNs406.convex_measure_lt_lem_300
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have h_exists_hyp_296 : ∀ k, (x.move (c.g j k).1).ConvexMeasureNs1992 (c.I' j k) := fun k =>
    hx.move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [deriv_coeff_nat_deg_le_lem_6, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => h_exists_hyp_296 k) fun k _ k' _ ne => hd ne⟩,
    core_arithmetic_eq_of_disjoint_lem_4 _ _ (c.I' j) h_exists_hyp_296 hd]
  congr 2
  funext k
  exact (convex_measure_eq_lem_3964 (c.g j k) ⟨_, hx⟩).symm

private noncomputable def cardDisjointDef {σ : Type} [Fintype σ] {I : σ → Finset CombinatoricsGraphNs16}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → convexMeasureDef_312}
    {I' : ∀ α, Fin (q α) → Finset CombinatoricsGraphNs16}
    (hg : ∀ α k, (coreArithmeticDef_826 (I α)).move (g α k).1 = coreArithmeticDef_826 (I' α k) ∧
      (IsTensorLiouvilleLtPred (I α)).move (g α k).1 = IsTensorLiouvilleLtPred (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    ConvexMeasureNs2000 (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  lin_indep_submodule_disjoint_exists_lem j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  core_arithmetic_exists_lem_1016 j k := (hg _ k).1
  prop_fld_552 j k := (hg _ k).2
  val_fld_254 := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem core_arithmetic_prop_of_matrix_disjoint_lem {σ : Type} [Fintype σ] {I : σ → Finset CombinatoricsGraphNs16}
    (lin_indep_submodule_disjoint_exists_lem : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → convexMeasureDef_312} {I' : ∀ α, Fin (q α) → Finset CombinatoricsGraphNs16}
    (core_arithmetic_exists_lem_1016 : ∀ α k, (coreArithmeticDef_826 (I α)).move (g α k).1 = coreArithmeticDef_826 (I' α k) ∧
      (IsTensorLiouvilleLtPred (I α)).move (g α k).1 = IsTensorLiouvilleLtPred (I' α k))
    (val_fld_254 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, ConvexMeasureNs406.ConvexMeasureNs1992 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun k => g α k • W.F x)) :
    matrixDef_136 v (fun i => (z i).1) a = matrixDef_136 v (fun i => (z i).2) a := by
  classical
  set c := cardDisjointDef lin_indep_submodule_disjoint_exists_lem pos core_arithmetic_exists_lem_1016 val_fld_254
  have h_exists_hyp_288 : ∀ i, ∃ x : Fin (Fintype.card σ) → ConvexMeasureNs406 CombinatoricsGraphNs16, (∀ j, (x j).ConvexMeasureNs1992 (c.I j)) ∧
      z i = (W.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with witt_subspace_eq_zero_lem_174 | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, fun _ => ConvexMeasureNs406.combinatorics_graph_prop_lem_654, ?_⟩
      rw [witt_subspace_eq_zero_lem_174, c.convex_measure_eq_lem_78.1, c.convex_measure_eq_lem_78.2, W.integral_ne_zero_lem_4]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, ConvexMeasureNs406.combinatorics_graph_prop_lem_654]
        exact hx
      · rw [hzi, ConvexMeasureNs406.abs_lt_lem_82, sum_zmod_eq_lem j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, sqrt_eq_lem_2 c j hx]
        rfl
  choose x hx hzx using h_exists_hyp_288
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
