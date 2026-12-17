module

public import Proofs.Measure.MeasureMatrixFilterDefs8

import Proofs.Measure.MeasureFilterEnnrealEq10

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
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace AuxNs1162
variable {W : AuxStruct53 K} (b : AuxNs1162 W)
theorem aux_eq_lem_7757 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem aux_lem_266 : Function.Injective (aux_sym_3844.aux_decl_926 b.φ (b.aux_sym_10934 Unit)) :=
  (aux_sym_3844.aux_lem_16599 _ _).injective
theorem aux_sym_127 : b.M.aux_sym_127 = 1 := b.aux_sym_10934.aux_sym_127.symm.trans W.mass
theorem aux_sym_9433 (g : aux_sym_4202 aux_sym_247) (x : aux_sym_1917 aux_sym_247) (a : ℝ) (h : x.AuxNs392) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  aux_sym_3844.AuxNs2400.aux_injective_lem_2 b.aux_sym_10934 <| by
    rw [b.map_act, b.aux_eq_lem_7757 h, W.aux_sym_9433 g x a h, b.aux_eq_lem_7757 (aux_sym_10855.move h g.2)]
theorem aux_lem_22826 {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (h' : x'.AuxNs392) (a a' : ℝ) :
    aux_sym_3844.aux_sym_6360 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      aux_sym_3844.aux_sym_6360 (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.aux_eq_lem_7757 h, ← b.aux_eq_lem_7757 h', ← AuxStruct26.Hom.aux_eq_lem_2067, b.aux_sym_10934]
theorem aux_decl_49 : AuxNs1559 aux_sym_1917.AuxNs392 b.F := fun I x x' hx hx' => by
  simpa only [b.aux_lem_22826 hx hx'] using W.chain I x x' hx hx'
theorem aux_lem_415 (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs392) (h' : x'.AuxNs392) : ∃ p q r, ∀ a a',
    aux_sym_3844.aux_sym_6360 (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = prodDef_43 p q r a a' := by
  simpa only [b.aux_lem_22826 h h'] using W.normal x x' h h'
theorem aux_sym_226 (ξ : ℝ≥0) (x : aux_sym_1917 aux_sym_247) (hξ : ξ ≠ 0) (h : x.AuxNs392) :
    b.F (x.aux_sym_226 ξ) = ξ • b.F x := b.aux_lem_266 <| by
  rw [b.map_F _ (aux_sym_10855.scale h (NNReal.coe_pos.2 hξ.bot_lt)), aux_sym_3844.aux_sym_10195,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.aux_lem_266 <| by
  rw [aux_sym_3844.aux_sym_1736, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ b.F x := b.aux_lem_266 <| by
  rw [aux_sym_3844.aux_sym_1736, aux_sym_3844.aux_sym_10195, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩, W.lift ϱ I x h]
theorem dist_eq_lem_139 {x x' : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) (h' : x'.AuxNs392) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (aux_sym_3844.aux_lem_16599 _ _).dist_eq]
theorem aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (h : x.AuxNs6217 I)
    (h' : x'.AuxNs6217 I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_eq_lem_139 ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.aux_sym_5311 ϱ I x x' h h',
    b.dist_eq_lem_139 ⟨I, h⟩ ⟨I, h'⟩]
theorem i_sup_lem_8 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → aux_sym_1917 aux_sym_247}
    (h : ∀ i, (y i).AuxNs392) (a : κ → ℝ) :
    aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((b.F (y i)).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := W.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.aux_sym_10934 ρ, b.aux_sym_10934.i_sup_eq_lem_71]
  simp only [AuxStruct26.Hom.aux_eq_lem_5192, b.aux_eq_lem_7757 (h _)]
theorem aux_decl_196 {m : ℕ} (c : AuxNs6246 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → aux_sym_1917 aux_sym_247) (a : κ → ℝ) (h : ∀ i j, (x i j).AuxNs6217 (c.I j)) :
    aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      aux_sym_3844.aux_sym_6360 (M := b.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i)
        ((b.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))) :=
  (b.i_sup_lem_8 v (fun i => (c.list_lem_20 (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.i_sup_lem_8 v (fun i => (c.list_lem_20 (h i)).2) a).symm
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
theorem aux_eq_lem_10387 : ∀ U ∈ W.aux_decl_72, ∃ V ∈ b.aux_decl_200.aux_decl_72, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.aux_eq_lem_7757 hx a⟩
theorem aux_eq_lem_2254 {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.aux_sym_995 W.aux_decl_72 ι) :
    b.aux_decl_200.M.aux_sym_995 b.aux_decl_200.aux_decl_72 ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := aux_sym_3844.aux_eq_lem_12122 b.φ b.aux_eq_lem_10387 hB
    ⟨A', hA', (aux_sym_3844.aux_eq_lem_5989 b.φ (b.aux_sym_10934 ι) A A').symm.trans_lt (e ▸ hd)⟩
end AuxNs1162
theorem aux_lem_6134 (W : AuxStruct53 K) :
    ∃ b : AuxNs1162 W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.aux_sym_995 W.aux_decl_72 ι := by
  classical
  have hF (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) :
      W.F x ∈ Set.range (aux_sym_3844.aux_decl_926 (W.M.auxDef_11972 W.aux_decl_72) (aux_sym_3844.aux_lem_20558 Unit)) := by
    rw [aux_sym_3844.aux_eq_lem_15461]; exact fun a => aux_sym_3844.aux_sym_7752 (AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := aux_sym_3844.AuxStruct247.aux_lem_7490 (𝒰 := W.aux_decl_72) (⟨W.act, W.fld_1840⟩ : aux_sym_3844.AuxStruct247 _ W.M)
    fun g U hU => aux_sym_3844.aux_sym_7752 (AuxStruct53.AuxNs457.aux_sym_47 (AuxStruct26.AuxNs457.gen hU) g)
  exact ⟨⟨W.M.gen W.aux_decl_72, W.M.auxDef_11972 W.aux_decl_72, aux_sym_3844.aux_lem_20558,
    fun x => if h : x.AuxNs392 then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => aux_sym_3844.aux_sym_2990⟩
end aux_sym_4249.aux_sym_1256
