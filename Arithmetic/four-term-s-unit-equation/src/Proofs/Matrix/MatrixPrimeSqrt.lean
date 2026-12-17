module

public import Proofs.Measure.MeasureIntegralLinearMapDefs
public import Proofs.Measure.MeasureFilterEnnrealEq5
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342
open aux_sym_10020

section Graph
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}
def matrixISupDef {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((y i).step (a i)))

theorem eq_of_matrix_lem_546 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      matrixISupDef v (fun i => (z i).1) a = matrixISupDef v (fun i => (z i).2) a) :
    ∃ (M₀ : aux_sym_3844.{0} K) (φ : M₀.toAuxStruct26.Hom M.toAuxStruct26) (ψ : M₀.toAuxStruct26.Hom N.toAuxStruct26)
      (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S),
      ∀ z ∈ R, ∃ x, aux_sym_3844.aux_decl_926 φ hφ x = z.1 ∧ aux_sym_3844.aux_decl_926 ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.auxDef_11972 𝒰).app Unit) := fun j =>
    (M.aux_iff_lem_470 𝒰).2 (M.aux_mem_lem_811 𝒰 (.gen ⟨j, rfl⟩))
  have inj := aux_sym_3844.aux_injective_lem_88 (ι := Unit) _ (M.aux_eq_lem_9667 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, h_step_26246, hψ⟩ := aux_sym_3844.aux_lem_83 (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (aux_sym_6440.aux_eq_lem_12571 le_rfl))) (aux_sym_6440.aux_eq_lem_12571 le_rfl)
    (fun ι _ => aux_sym_3844.aux_eq_lem_6981 (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.aux_eq_lem_9667 𝒰, aux_sym_3844.i_sup_eq_lem_26]
      simp only [AuxStruct26.Hom.aux_eq_lem_5192, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.auxDef_11972 𝒰, ψ, M.aux_eq_lem_9667 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := aux_sym_3844.aux_eq_lem_2968 _ (M.aux_eq_lem_9667 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, aux_sym_6440.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [aux_sym_3844.aux_eq_lem_13902, this]
  exact h_step_26246 (some (⟨z, hz⟩, a))
end Graph

theorem aux_lem_31631 {p : ℕ} [Fact p.Prime] {M₀ M N : aux_sym_3844.{0} (aux_sym_7932 p)} (φ : M₀.toAuxStruct26.Hom M.toAuxStruct26)
    (ψ : M₀.toAuxStruct26.Hom N.toAuxStruct26) (hφ) (hψ) : AuxNs1320 (Set.range fun x => (aux_sym_3844.aux_decl_926 φ hφ x, aux_sym_3844.aux_decl_926 ψ hψ x)) where
  zero := ⟨0, Prod.ext (aux_eq_zero_lem_1355 φ hφ) (aux_eq_zero_lem_1355 ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (aux_sym_10195 φ hφ c x) (aux_sym_10195 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (aux_sym_1736 φ hφ x y) (aux_sym_1736 ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (aux_lem_22905 φ hφ).dist_eq, (aux_lem_22905 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (aux_sym_138 p), Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v ∈ C := fun v aux_sym_6589 => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
      rwa [Function.leftInverse_invFun (aux_sym_138 p).injective]
    refine ⟨aux_sym_312 p C x s, Prod.ext ?_ ?_⟩
    · exact (aux_eq_lem_12801 p _ _ _ φ hφ).symm.trans (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => congrArg Prod.fst (hx _ (node v aux_sym_6589)))
    · exact (aux_eq_lem_12801 p _ _ _ ψ hψ).symm.trans (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => congrArg Prod.snd (hx _ (node v aux_sym_6589)))

section Power
variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem eq_of_finset_lem_51 {J : Type} (s : Finset J) (x : J → aux_sym_1917 aux_sym_247) (A : J → Finset aux_sym_247) (h : ∀ j, (x j).AuxNs6217 (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (aux_sym_1917.aux_sym_39 s x) = aux_sym_4518 s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (aux_sym_1917.aux_sym_39 l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, aux_sym_1917.aux_eq_lem_8, W.aux_sym_7334]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, aux_sym_1917.eq_of_finset_lem_8, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (aux_sym_1917.i_union_of_finset_lem_4 _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, aux_sym_4518] using list _ s.nodup_toList

theorem aux_eq_lem_200 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → aux_sym_1917 aux_sym_247}
    (h : ∀ i ≠ j, x i = aux_sym_1917.aux_sym_256) : aux_sym_1917.aux_sym_39 Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → aux_sym_1917.aux_sym_39 s x = aux_sym_1917.aux_sym_256 := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact aux_sym_1917.aux_eq_lem_8 x
    | insert i s _ ih =>
      rw [aux_sym_1917.eq_of_finset_lem_8, ih fun h' => hs (Finset.mem_insert_of_mem h'), aux_sym_1917.aux_sym_627]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), aux_sym_1917.eq_of_finset_lem_8, zero _ (Finset.notMem_erase _ _), aux_sym_1917.aux_sym_627]

theorem sqrt_nnreal_lem {m : ℕ} (c : AuxNs6246 m) (j : Fin m) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .aux_sym_256) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • aux_sym_4518 Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).AuxNs6217 (c.I' j k) := fun k => hx.move (c.aux_sym_8187 j k) (c.fld_771 j k)
  have aux_sym_9193 : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [AuxNs6246.pow, aux_sym_1917.finset_list_eq_lem, aux_eq_lem_200 j fun i hi => ?_, Function.update_self, aux_sym_1917.finset_list_eq_lem, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun k _ => on k) fun _ _ _ _ ne => aux_sym_9193 ne⟩,
    eq_of_finset_lem_51 _ _ _ on aux_sym_9193]
  · exact congrArg _ (aux_eq_lem_11186 fun k _ => (aux_eq_lem_8788 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, aux_sym_1917.aux_sym_10017]
    rw [aux_sym_1917.finset_list_eq_lem, aux_eq_lem_200 ⟨0, c.pos i⟩ fun _ _ => rfl, aux_sym_1917.aux_eq_lem_12311 (pos i)]

theorem eq_of_matrix_sqrt_lem {σ : Type} [Fintype σ] {I : σ → Finset aux_sym_247} (aux_sym_9193 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → auxDef_4947} {I' : ∀ α, Fin (q α) → Finset aux_sym_247}
    (aux_sym_8187 : ∀ α k, (aux_sym_3124 (I α)).move (g α k).1 = aux_sym_3124 (I' α k) ∧ (aux_sym_90 (I α)).move (g α k).1 = aux_sym_90 (I' α k))
    (aux_sym_809 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, aux_sym_1917.AuxNs6217 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun k => g α k • W.F x)) :
    matrixISupDef v (fun i => (z i).1) a = matrixISupDef v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : AuxNs6246 (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => aux_sym_9193 (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (aux_sym_8187 _ k).1, fun j k => (aux_sym_8187 _ k).2,
    fun _ _ ne => aux_sym_809 (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have aux_sym_8746 : ∀ i, ∃ x : Fin (Fintype.card σ) → aux_sym_1917 aux_sym_247, (∀ j, (x j).AuxNs6217 (c.I j)) ∧
      (z i).1 = W.F (aux_sym_1917.listDef_84 (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .aux_sym_256, fun _ => aux_sym_1917.aux_lem_14245, by rw [c.list_eq_lem.2, W.aux_sym_7334], by rw [c.list_eq_lem.1, W.aux_sym_7334]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .aux_sym_256) j x, fun j' => ?_, ?_, (sqrt_nnreal_lem c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact aux_sym_1917.aux_lem_14245
    · rw [aux_sym_1917.finset_list_eq_lem, aux_eq_lem_200 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using aux_sym_8746
  simp only [matrixISupDef, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end aux_sym_4249.aux_sym_1256.AuxNs6342
