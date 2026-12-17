module

public import Proofs.Measure.MeasureMatrixFilterDefs3
import Proofs.Measure.MeasureFilterEnnrealEq5

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {K : Type} [Field K]

structure AuxNs1162 (W : AuxStruct53 K) where
  M : aux_sym_3844.{0} K
  φ : M.toAuxStruct26.Hom W.M.toAuxStruct26
  aux_sym_10934 : aux_sym_3844.AuxNs2400 φ
  F : aux_sym_1917 aux_sym_247 → M.F
  map_F : ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs392 → aux_sym_3844.aux_decl_926 φ (aux_sym_10934 Unit) (F x) = W.F x
  act : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace AuxNs1162
variable {W : AuxStruct53 K} (b : AuxNs1162 W)
theorem aux_eq_lem_7757 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, aux_sym_3844.aux_eq_lem_13902]
theorem aux_lem_266 : Function.Injective (aux_sym_3844.aux_decl_926 b.φ (b.aux_sym_10934 Unit)) := (aux_sym_3844.aux_lem_16599 _ _).injective
theorem aux_sym_127 : b.M.aux_sym_127 = 1 := b.aux_sym_10934.aux_sym_127.symm.trans W.mass
theorem aux_sym_9433 (g : aux_sym_4202 aux_sym_247) (x : aux_sym_1917 aux_sym_247) (a : ℝ) (h : x.AuxNs392) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.aux_sym_10934.aux_injective_lem_2 <| by
  rw [b.map_act, b.aux_eq_lem_7757 h, b.aux_eq_lem_7757 (h.move g.2), W.aux_sym_9433 g x a h]
theorem aux_lem_22826 {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (h' : x'.AuxNs392) (a a' : ℝ) :
    aux_sym_3844.aux_sym_6360 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      aux_sym_3844.aux_sym_6360 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.aux_sym_10934, b.φ.aux_eq_lem_2067, b.aux_eq_lem_7757 h, b.aux_eq_lem_7757 h']
theorem aux_decl_49 : AuxNs1559 aux_sym_1917.AuxNs392 b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.aux_lem_22826 h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem aux_lem_415 (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs392) (h' : x'.AuxNs392) : ∃ p q r, ∀ a a',
    aux_sym_3844.aux_sym_6360 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = prodDef_43 p q r a a' := by
  simpa only [b.aux_lem_22826 h h'] using W.normal x x' h h'
theorem aux_sym_226 (ξ : ℝ≥0) (x : aux_sym_1917 aux_sym_247) (hξ : ξ ≠ 0) (h : x.AuxNs392) : b.F (x.aux_sym_226 ξ) = ξ • b.F x :=
  b.aux_lem_266 <| by
    have plus : (x.aux_sym_226 ξ).AuxNs392 := h.imp fun _ hI => hI.aux_sym_226 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [aux_sym_3844.aux_sym_10195, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.aux_lem_266 <| by
  rw [aux_sym_3844.aux_sym_1736, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ b.F x := b.aux_lem_266 <| by
  rw [aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_10195, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem dist_eq_lem_139 {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (h' : x'.AuxNs392) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (aux_sym_3844.aux_lem_16599 _ _).dist_eq]
theorem aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_eq_lem_139 ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist_eq_lem_139 ⟨_, h⟩ ⟨_, h'⟩,
    W.aux_sym_5311 ϱ I x x' h h']
theorem i_sup_lem_8 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → aux_sym_1917 aux_sym_247} (h : ∀ i, (y i).AuxNs392) (a : κ → ℝ) :
    aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((b.F (y i)).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := W.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.aux_sym_10934, b.aux_sym_10934.i_sup_eq_lem_71]
  simp only [b.φ.aux_eq_lem_5192, b.aux_eq_lem_7757 (h _)]
theorem aux_decl_196 {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ) (h : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i)
        ((b.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))) := by
  rw [b.i_sup_lem_8 v fun i => (c.list_lem_20 (h i)).1, b.i_sup_lem_8 v fun i => (c.list_lem_20 (h i)).2, W.power c v x a h]

def aux_decl_200 : AuxStruct53 K where
  M := b.M
  mass := b.aux_sym_127
  F := b.F
  act := b.act.toAuxStruct247
  fld_1840 := b.act.aux_sym_6360
  aux_sym_9433 := b.aux_sym_9433
  chain := b.aux_decl_49
  normal := b.aux_lem_415
  scale := b.aux_sym_226
  add := b.add
  lift := b.lift
  aux_sym_5311 := b.aux_sym_5311
  power := b.aux_decl_196
theorem aux_eq_lem_98 (g : aux_sym_4202 aux_sym_247) (y : b.aux_decl_200.M.F) :
    aux_sym_3844.aux_decl_926 b.φ (b.aux_sym_10934 Unit) (g • y) = g • aux_sym_3844.aux_decl_926 b.φ (b.aux_sym_10934 Unit) y :=
  aux_sym_6440.ext (funext fun a => b.map_act g Unit (y.step a))
theorem aux_eq_lem_10387 : ∀ U ∈ W.aux_decl_72, ∃ V ∈ b.aux_decl_200.aux_decl_72, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.aux_eq_lem_7757 h a⟩
theorem aux_eq_lem_2254 {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.aux_sym_995 W.aux_decl_72 ι) :
    b.aux_decl_200.M.aux_sym_995 b.aux_decl_200.aux_decl_72 ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := aux_sym_3844.aux_eq_lem_12122 b.φ b.aux_eq_lem_10387 hB
  exact ⟨B', hB', (b.aux_sym_10934.aux_decl_247 S B').symm.trans_lt d⟩
end AuxNs1162

theorem aux_lem_6134 (W : AuxStruct53 K) :
    ∃ b : AuxNs1162 W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.aux_sym_995 W.aux_decl_72 ι := by
  have aux_sym_8746 : ∀ x : aux_sym_1917 aux_sym_247, ∃ y : (W.M.gen W.aux_decl_72).F, x.AuxNs392 →
      aux_sym_3844.aux_decl_926 (W.M.auxDef_11972 W.aux_decl_72) (aux_sym_3844.aux_lem_20558 Unit) y = W.F x := fun x => by
    by_cases h : x.AuxNs392
    · obtain ⟨y, hy⟩ := (aux_sym_3844.aux_eq_lem_15461 (M := W.M) (𝒰 := W.aux_decl_72)).ge
        fun a => aux_sym_3844.aux_sym_7752 (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using aux_sym_8746
  obtain ⟨act, hact⟩ := aux_sym_3844.AuxStruct247.aux_lem_7490 (𝒰 := W.aux_decl_72) ⟨W.act, W.fld_1840⟩
    fun g _ hU => aux_sym_3844.aux_sym_7752 (AuxStruct53.AuxNs457.aux_sym_47 (.gen hU) g)
  exact ⟨⟨_, _, aux_sym_3844.aux_lem_20558, F, hF, act, hact⟩, fun _ _ => aux_sym_3844.aux_sym_2990⟩

end aux_sym_4249.aux_sym_1256
