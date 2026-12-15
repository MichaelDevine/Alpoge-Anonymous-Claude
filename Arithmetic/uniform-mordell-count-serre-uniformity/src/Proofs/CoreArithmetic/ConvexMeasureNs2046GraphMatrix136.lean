module

public import Proofs.ConvexMeasure.MatrixLinearNs370TwoConvexMeasureNs90
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open CoreArithmeticNs3666

section Graph
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}
def matrixDef_136 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((y i).step (a i)))

theorem core_arithmetic_exists_of_matrix_lem_20 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      matrixDef_136 v (fun i => (z i).1) a = matrixDef_136 v (fun i => (z i).2) a) :
    ∃ (M₀ : ConvexMeasureNs826.{0} K) (φ : M₀.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (ψ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
      (hφ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)
      (hψ : ∀ S : M₀.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (ψ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S),
      ∀ z ∈ R, ∃ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x = z.1 ∧ ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.convexMeasureDef_748 𝒰).app Unit) := fun j =>
    (M.convex_measure_iff_lem_78 𝒰).2 (M.convex_measure_exists_lem_152 𝒰 (.gen ⟨j, rfl⟩))
  have inj := ConvexMeasureNs826.inj_eq_lem_120 (ι := Unit) _ (M.convex_measure_iff_lem_228 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, h_step_hyp_29700, hψ⟩ := ConvexMeasureNs826.artin_galois_eq_lem_14 (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (FilteredRingGrading.convex_measure_lt_lem_302 le_rfl))) (FilteredRingGrading.convex_measure_lt_lem_302 le_rfl)
    (fun ι _ => ConvexMeasureNs826.convex_measure_eq_lem_3176 (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.convex_measure_iff_lem_228 𝒰, ConvexMeasureNs826.convex_measure_eq_lem_2530]
      simp only [CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.convexMeasureDef_748 𝒰, ψ, M.convex_measure_iff_lem_228 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := ConvexMeasureNs826.convex_measure_eq_lem_1350 _ (M.convex_measure_iff_lem_228 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, FilteredRingGrading.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6416, this]
  exact h_step_hyp_29700 (some (⟨z, hz⟩, a))
end Graph

theorem core_arithmetic_eq_of_prime_lem_124 {p : ℕ} [Fact p.Prime] {M₀ M N : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (φ : M₀.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (ψ : M₀.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ) (hψ) : ConvexMeasureNs372 (Set.range fun x => (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ hψ x)) where
  zero := ⟨0, Prod.ext (convex_measure_eq_zero_lem_734 φ hφ) (convex_measure_eq_zero_lem_734 ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (convex_measure_eq_zero_lem_1064 φ hφ c x) (convex_measure_eq_zero_lem_1064 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (convex_measure_eq_lem_1150 φ hφ x y) (convex_measure_eq_lem_1150 ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (convex_measure_eq_lem_5174 φ hφ).dist_eq, (convex_measure_eq_lem_5174 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (linear_recurrence_le_lem p), Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v ∈ C := fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
      rwa [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]
    refine ⟨zmodDef_6 p C x s, Prod.ext ?_ ?_⟩
    · exact (convex_measure_prop_lem_1358 p _ _ _ φ hφ).symm.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => congrArg Prod.fst (hx _ (node v core_arithmetic_eq_lem_15176)))
    · exact (convex_measure_prop_lem_1358 p _ _ _ ψ hψ).symm.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => congrArg Prod.snd (hx _ (node v core_arithmetic_eq_lem_15176)))

section Power
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem core_arithmetic_eq_of_disjoint_lem_4 {J : Type} (s : Finset J) (x : J → ConvexMeasureNs406 CombinatoricsGraphNs16) (A : J → Finset CombinatoricsGraphNs16) (h : ∀ j, (x j).ConvexMeasureNs1992 (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s x) = core_arithmetic_prop_lem_1546 s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (ConvexMeasureNs406.core_arithmetic_prop_lem_8 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, ConvexMeasureNs406.convex_measure_eq_lem_6, W.integral_ne_zero_lem_4]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, ConvexMeasureNs406.convex_measure_eq_lem_114, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, core_arithmetic_prop_lem_1546] using list _ s.nodup_toList

theorem sum_zmod_eq_lem {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ i ≠ j, x i = ConvexMeasureNs406.mvpoly_poly_eq_lem_20) : ConvexMeasureNs406.core_arithmetic_prop_lem_8 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → ConvexMeasureNs406.core_arithmetic_prop_lem_8 s x = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact ConvexMeasureNs406.convex_measure_eq_lem_6 x
    | insert i s _ ih =>
      rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ih fun h' => hs (Finset.mem_insert_of_mem h'), ConvexMeasureNs406.convex_measure_eq_lem_310]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), ConvexMeasureNs406.convex_measure_eq_lem_114, zero _ (Finset.notMem_erase _ _), ConvexMeasureNs406.convex_measure_eq_lem_310]

theorem sqrt_eq_lem_2 {m : ℕ} (c : ConvexMeasureNs2000 m) (j : Fin m) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .mvpoly_poly_eq_lem_20) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).ConvexMeasureNs1992 (c.I' j k) := fun k => hx.move (c.core_arithmetic_exists_lem_1016 j k) (c.prop_fld_552 j k)
  have lin_indep_submodule_disjoint_exists_lem : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [ConvexMeasureNs2000.pow, ConvexMeasureNs406.abs_lt_lem_82, sum_zmod_eq_lem j fun i hi => ?_, Function.update_self, ConvexMeasureNs406.abs_lt_lem_82, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => on k) fun _ _ _ _ ne => lin_indep_submodule_disjoint_exists_lem ne⟩,
    core_arithmetic_eq_of_disjoint_lem_4 _ _ _ on lin_indep_submodule_disjoint_exists_lem]
  · exact congrArg _ (convex_measure_eq_lem_5068 fun k _ => (convex_measure_eq_lem_3964 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764]
    rw [ConvexMeasureNs406.abs_lt_lem_82, sum_zmod_eq_lem ⟨0, c.pos i⟩ fun _ _ => rfl, ConvexMeasureNs406.convex_measure_lt_lem_300 (pos i)]

theorem core_arithmetic_prop_of_matrix_disjoint_lem {σ : Type} [Fintype σ] {I : σ → Finset CombinatoricsGraphNs16} (lin_indep_submodule_disjoint_exists_lem : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → convexMeasureDef_312} {I' : ∀ α, Fin (q α) → Finset CombinatoricsGraphNs16}
    (core_arithmetic_exists_lem_1016 : ∀ α k, (coreArithmeticDef_826 (I α)).move (g α k).1 = coreArithmeticDef_826 (I' α k) ∧ (IsTensorLiouvilleLtPred (I α)).move (g α k).1 = IsTensorLiouvilleLtPred (I' α k))
    (val_fld_254 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, ConvexMeasureNs406.ConvexMeasureNs1992 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • core_arithmetic_prop_lem_1546 Finset.univ fun k => g α k • W.F x)) :
    matrixDef_136 v (fun i => (z i).1) a = matrixDef_136 v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : ConvexMeasureNs2000 (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => lin_indep_submodule_disjoint_exists_lem (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (core_arithmetic_exists_lem_1016 _ k).1, fun j k => (core_arithmetic_exists_lem_1016 _ k).2,
    fun _ _ ne => val_fld_254 (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have coreArithmeticDef_2316 : ∀ i, ∃ x : Fin (Fintype.card σ) → ConvexMeasureNs406 CombinatoricsGraphNs16, (∀ j, (x j).ConvexMeasureNs1992 (c.I j)) ∧
      (z i).1 = W.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .mvpoly_poly_eq_lem_20, fun _ => ConvexMeasureNs406.combinatorics_graph_prop_lem_654, by rw [c.convex_measure_eq_lem_78.2, W.integral_ne_zero_lem_4], by rw [c.convex_measure_eq_lem_78.1, W.integral_ne_zero_lem_4]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .mvpoly_poly_eq_lem_20) j x, fun j' => ?_, ?_, (sqrt_eq_lem_2 c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact ConvexMeasureNs406.combinatorics_graph_prop_lem_654
    · rw [ConvexMeasureNs406.abs_lt_lem_82, sum_zmod_eq_lem j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using coreArithmeticDef_2316
  simp only [matrixDef_136, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
