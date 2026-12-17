module

public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureFilterEnnrealEq10
public import Proofs.Metric.DistNnrealFinsetEq12

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_8788)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020

section Graph

variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K}

def matrixISupDef {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  aux_sym_3844.aux_sym_6360 (M := M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((y i).step (a i)))

theorem eq_of_matrix_lem_546 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F)
      (a : κ → ℝ), (∀ i, z i ∈ R) → matrixISupDef v (fun i => (z i).1) a = matrixISupDef v (fun i => (z i).2) a) :
    ∃ (M₀ : aux_sym_3844.{0} K) (φ : M₀.toAuxStruct26.Hom M.toAuxStruct26) (ψ : M₀.toAuxStruct26.Hom N.toAuxStruct26)
      (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S),
      ∀ z ∈ R, ∃ x, aux_sym_3844.aux_decl_926 φ hφ x = z.1 ∧ aux_sym_3844.aux_decl_926 ψ hψ x = z.2 := by
  classical
  let T := {t : (M.F × N.F) × ℝ // t.1 ∈ R}
  let aux_sym_1281 : Set (M.Sub Unit) := Set.range fun t : T => t.1.1.1.step t.1.2
  let φ := M.auxDef_11972 aux_sym_1281
  have hφ : ∀ (ι : Type) [Fintype ι] (A : (M.gen aux_sym_1281).Sub ι), aux_sym_3844.aux_sym_6360 (φ.app ι A) = aux_sym_3844.aux_sym_6360 A :=
    fun _ _ => aux_sym_3844.aux_eq_lem_9667 M aux_sym_1281
  choose S hS using fun t : T => (aux_sym_3844.aux_iff_lem_470 M aux_sym_1281).2
    (aux_sym_3844.aux_mem_lem_811 M aux_sym_1281 (.gen ⟨t, rfl⟩))
  let U : Option T → (M.gen aux_sym_1281).Sub Unit := fun o => o.elim ⊤ S
  let V : Option T → N.Sub Unit := fun o => o.elim ⊤ fun t => t.1.1.2.step t.1.2
  have hgen : ∀ (ι : Type) [Fintype ι], (M.gen aux_sym_1281).aux_sym_995 (Set.range U) ι = Set.univ := fun ι _ =>
    aux_sym_3844.aux_eq_lem_6981 fun _ ⟨t, ht⟩ => ⟨S t, ⟨some t, rfl⟩, (hS t).trans ht⟩
  let pair : Option T → M.F × N.F := fun o => o.elim (0, 0) fun t => t.1.1
  let level : Option T → ℝ := fun o => o.elim 0 fun t => t.1.2
  have h_step_16059 : ∀ o, pair o ∈ R := by rintro (_ | t); exacts [h0, t.2]
  have hU : ∀ o, φ.app Unit (U o) = (pair o).1.step (level o) := by
    rintro (_ | t)
    exacts [by simpa [U, pair, level, aux_sym_6440.aux_sym_8603] using φ.aux_eq_lem_15408, hS t]
  have hV : ∀ o, V o = (pair o).2.step (level o) := by
    rintro (_ | t) <;> simp [V, pair, level, aux_sym_6440.aux_sym_8603]
  have h_step_26873 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι K),
      aux_sym_3844.aux_sym_6360 (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))) =
        aux_sym_3844.aux_sym_6360 (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (V (a i))) := by
    intro ι κ _ _ a t
    rw [← hφ κ (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (U (a i))), aux_sym_3844.i_sup_eq_lem_26]
    simp only [AuxStruct26.Hom.aux_eq_lem_5192, hU, hV]
    exact h t (fun i => pair (a i)) (fun i => level (a i)) fun i => h_step_16059 (a i)
  obtain ⟨ψ, h_step_26246, hψ⟩ := aux_sym_3844.aux_lem_83 (M.gen aux_sym_1281) N U V rfl rfl hgen h_step_26873
  refine ⟨M.gen aux_sym_1281, φ, ψ, hφ Unit, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := aux_sym_3844.aux_eq_lem_2968 φ (hφ Unit) (y := z.1) fun a => ⟨S ⟨(z, a), hz⟩, hS _⟩
  exact ⟨x, hx, aux_sym_6440.ext (funext fun a => (congrArg (ψ.app Unit) (aux_sym_3844.aux_injective_lem_88 φ (hφ Unit)
    ((congrArg (aux_sym_6440.step · a) hx).trans (hS ⟨(z, a), hz⟩).symm))).trans (h_step_26246 (some ⟨(z, a), hz⟩)))⟩

end Graph

theorem aux_lem_31631 {p : ℕ} [Fact p.Prime] {M₀ M N : aux_sym_3844.{0} (aux_sym_7932 p)} (φ : M₀.toAuxStruct26.Hom M.toAuxStruct26)
    (ψ : M₀.toAuxStruct26.Hom N.toAuxStruct26) (hφ) (hψ) :
    AuxNs1320 (Set.range fun x => (aux_sym_3844.aux_decl_926 φ hφ x, aux_sym_3844.aux_decl_926 ψ hψ x)) := by
  refine
    { zero := ⟨0, Prod.ext (aux_sym_3844.aux_eq_zero_lem_1355 φ hφ) (aux_sym_3844.aux_eq_zero_lem_1355 ψ hψ)⟩
      smul := ?_, box := ?_, closed := ?_, fib := ?_ }
  · rintro c _ _ ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (aux_sym_3844.aux_sym_10195 φ hφ c x) (aux_sym_3844.aux_sym_10195 ψ hψ c x)⟩
  · rintro _ _ _ _ ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨aux_sym_10020.box x y, Prod.ext (aux_sym_3844.aux_sym_1736 φ hφ x y) (aux_sym_3844.aux_sym_1736 ψ hψ x y)⟩
  · exact (Isometry.of_dist_eq fun x y => by
      rw [Prod.dist_eq, (aux_sym_3844.aux_lem_16599 φ hφ).dist_eq, (aux_sym_3844.aux_lem_16599 ψ hψ).dist_eq,
        max_self]).isClosedEmbedding.isClosed_range
  · classical
    intro nodes z z' s hz
    choose x hx using hz
    let y : OnePoint (ZMod p) → M₀.F := fun v => if h : v ∈ nodes then x v h else 0
    refine ⟨aux_sym_312 p nodes y s, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [aux_sym_312, aux_sym_312, ← aux_eq_lem_12801] <;>
      refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_ <;>
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 aux_sym_6589 <;>
      rw [Function.leftInverse_invFun (aux_sym_138 p).injective u] <;>
      simp [y, hu, Prod.mk.inj (hx u hu)]

section Power

variable {K : Type} [Field K] {W : AuxStruct53 K}

private theorem aux_lem_183 {J : Type} [DecidableEq J] (s : Finset J) {x : J → aux_sym_1917 aux_sym_247}
    (hx : ∀ i ∈ s, x i = aux_sym_1917.aux_sym_256) : aux_sym_1917.aux_sym_39 s x = aux_sym_1917.aux_sym_256 := by
  induction s using Finset.induction_on with
  | empty => exact aux_sym_1917.aux_eq_lem_8 x
  | insert j s hj ih => rw [aux_sym_1917.eq_of_finset_lem_8, hx j (Finset.mem_insert_self j s),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi), aux_sym_1917.aux_sym_627]

private theorem eq_of_list_lem {J : Type} [DecidableEq J] (x : J → aux_sym_1917 aux_sym_247) (l : List J)
    (hl : l.Nodup) : aux_sym_1917.aux_sym_39 l.toFinset x = l.foldr (fun j y => (x j).add y) aux_sym_1917.aux_sym_256 := by
  induction l with
  | nil => exact aux_sym_1917.aux_eq_lem_8 x
  | cons j l ih => rw [List.toFinset_cons, aux_sym_1917.eq_of_finset_lem_8, ih hl.of_cons, List.foldr_cons]

private theorem of_finset_list_lem_4 {J : Type} [DecidableEq J] (x : J → aux_sym_1917 aux_sym_247) (A : J → Finset aux_sym_247)
    (hx : ∀ j, (x j).AuxNs6217 (A j)) (hA : Pairwise fun i j => Disjoint (A i) (A j)) (l : List J)
    (hl : l.Nodup) : W.F (l.foldr (fun j y => (x j).add y) aux_sym_1917.aux_sym_256) =
      (l.map fun j => W.F (x j)).foldr aux_sym_10020.box 0 := by
  induction l with
  | nil => exact W.aux_sym_7334
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hl).1
    have h_step_12352 : (l.foldr (fun j y => (x j).add y) aux_sym_1917.aux_sym_256).AuxNs6217 (l.toFinset.biUnion A) := by
      rw [← eq_of_list_lem x l hl.of_cons]
      exact aux_sym_1917.i_union_of_finset_lem_4 _ x A (fun i _ => hx i) fun i _ k _ ne => hA ne
    have hdisj : Disjoint (A j) (l.toFinset.biUnion A) := Finset.disjoint_biUnion_right _ _ _
      |>.2 fun i hi => hA fun e => hj (e ▸ List.mem_toFinset.1 hi)
    rw [List.foldr_cons, W.add _ _ _ _ (hx j) h_step_12352 hdisj, ih hl.of_cons, List.map_cons,
      List.foldr_cons]

theorem eq_of_finset_lem_51 {J : Type} (s : Finset J) (x : J → aux_sym_1917 aux_sym_247) (A : J → Finset aux_sym_247)
    (h : ∀ j, (x j).AuxNs6217 (A j)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    W.F (aux_sym_1917.aux_sym_39 s x) = aux_sym_4518 s fun j => W.F (x j) := by
  classical
  conv_lhs => rw [← Finset.toList_toFinset s]
  rw [eq_of_list_lem x _ s.nodup_toList, of_finset_list_lem_4 x A h hd _ s.nodup_toList]
  rfl

theorem aux_eq_lem_200 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → aux_sym_1917 aux_sym_247}
    (h : ∀ i ≠ j, x i = aux_sym_1917.aux_sym_256) : aux_sym_1917.aux_sym_39 Finset.univ x = x j := by
  rw [← Finset.insert_erase (Finset.mem_univ j), aux_sym_1917.eq_of_finset_lem_8,
    aux_lem_183 _ fun i hi => h i (Finset.ne_of_mem_erase hi), aux_sym_1917.aux_sym_627]

theorem sqrt_nnreal_lem {m : ℕ} (c : AuxNs6246 m) (j : Fin m) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .aux_sym_256) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • aux_sym_4518 Finset.univ fun k => c.g j k • W.F x := by
  have aux_sym_5406 : c.pow (Function.update (fun _ => aux_sym_1917.aux_sym_256) j x) =
      (aux_sym_1917.aux_sym_39 Finset.univ fun k => x.move (c.g j k).1).aux_sym_226 (1 / √(c.q j : ℝ)) := by
    rw [AuxNs6246.pow, aux_sym_1917.finset_list_eq_lem, aux_eq_lem_200 j fun i hi => ?_]
    · rw [Function.update_self, aux_sym_1917.finset_list_eq_lem]
    · rw [Function.update_of_ne hi, aux_sym_1917.finset_list_eq_lem]
      simp only [aux_sym_1917.aux_sym_10017]
      rw [aux_lem_183 _ fun _ _ => rfl, aux_sym_1917.aux_eq_lem_12311
        (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos i))))]
  have h_step_35000 : ∀ k, (x.move (c.g j k).1).AuxNs6217 (c.I' j k) := fun k =>
    hx.move (c.aux_sym_8187 j k) (c.fld_771 j k)
  have hd : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.aux_sym_809 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  have hcoe : ((NNReal.sqrt (c.q j))⁻¹ : NNReal) = (1 / √(c.q j : ℝ) : ℝ) := by simp
  rw [aux_sym_5406, ← hcoe,
    W.scale _ _ (by simpa using (c.pos j).ne')
      ⟨_, aux_sym_1917.i_union_of_finset_lem_4 _ _ _ (fun k _ => h_step_35000 k) fun k _ k' _ ne => hd ne⟩,
    eq_of_finset_lem_51 _ _ (c.I' j) h_step_35000 hd]
  congr 2
  funext k
  exact (aux_eq_lem_8788 (c.g j k) ⟨_, hx⟩).symm

private noncomputable def finsetCardDef_25 {σ : Type} [Fintype σ] {I : σ → Finset aux_sym_247}
    (hI : Pairwise fun α β => Disjoint (I α) (I β)) {q : σ → ℕ} (hq : ∀ α, 0 < q α)
    {g : ∀ α, Fin (q α) → auxDef_4947}
    {I' : ∀ α, Fin (q α) → Finset aux_sym_247}
    (hg : ∀ α k, (aux_sym_3124 (I α)).move (g α k).1 = aux_sym_3124 (I' α k) ∧
      (aux_sym_90 (I α)).move (g α k).1 = aux_sym_90 (I' α k))
    (hI' : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2)) :
    AuxNs6246 (Fintype.card σ) where
  I j := I ((Fintype.equivFin σ).symm j)
  aux_sym_9193 j j' ne := hI ((Fintype.equivFin σ).symm.injective.ne ne)
  q j := q ((Fintype.equivFin σ).symm j)
  pos j := hq _
  g j k := g _ k
  I' j k := I' _ k
  aux_sym_8187 j k := (hg _ k).1
  fld_771 j k := (hg _ k).2
  aux_sym_809 := by
    rintro ⟨a, k⟩ ⟨b, l⟩ ne
    refine hI' (i := ⟨_, k⟩) (j := ⟨_, l⟩) fun e => ne ?_
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := (Fintype.equivFin σ).symm.injective e₁
    rw [eq_of_heq e₂]

theorem eq_of_matrix_sqrt_lem {σ : Type} [Fintype σ] {I : σ → Finset aux_sym_247}
    (aux_sym_9193 : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → auxDef_4947} {I' : ∀ α, Fin (q α) → Finset aux_sym_247}
    (aux_sym_8187 : ∀ α k, (aux_sym_3124 (I α)).move (g α k).1 = aux_sym_3124 (I' α k) ∧
      (aux_sym_90 (I α)).move (g α k).1 = aux_sym_90 (I' α k))
    (aux_sym_809 : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, aux_sym_1917.AuxNs6217 x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun k => g α k • W.F x)) :
    matrixISupDef v (fun i => (z i).1) a = matrixISupDef v (fun i => (z i).2) a := by
  classical
  set c := finsetCardDef_25 aux_sym_9193 pos aux_sym_8187 aux_sym_809
  have h_step_33783 : ∀ i, ∃ x : Fin (Fintype.card σ) → aux_sym_1917 aux_sym_247, (∀ j, (x j).AuxNs6217 (c.I j)) ∧
      z i = (W.F (aux_sym_1917.listDef_84 (List.ofFn x)), W.F (c.pow x)) := by
    intro i
    rcases hz i with aux_sym_6647 | ⟨α, x, hx, hzi⟩
    · refine ⟨fun _ => aux_sym_1917.aux_sym_256, fun _ => aux_sym_1917.aux_lem_14245, ?_⟩
      rw [aux_sym_6647, c.list_eq_lem.1, c.list_eq_lem.2, W.aux_sym_7334]
    · obtain ⟨j, rfl⟩ := (Fintype.equivFin σ).symm.surjective α
      refine ⟨Function.update (fun _ => aux_sym_1917.aux_sym_256) j x, fun j' => ?_, ?_⟩
      · by_cases h : j' = j <;> simp [h, aux_sym_1917.aux_lem_14245]
        exact hx
      · rw [hzi, aux_sym_1917.finset_list_eq_lem, aux_eq_lem_200 j fun i hi => Function.update_of_ne hi _ _,
          Function.update_self, sqrt_nnreal_lem c j hx]
        rfl
  choose x hx hzx using h_step_33783
  simp only [hzx]
  exact (W.power c v x a hx).symm

end Power

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
