module
public import Proofs.Topology.TendstoEventuallyNhdsNeZero

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1795
open AuxStruct315
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

private theorem aux_le_lem_6214 {L : Type*} [Lattice L] [AuxStruct315 L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ aux_decl_247 c b := by
  linarith [aux_le_lem_7259 a b c, aux_sym_7315 h, aux_eq_lem_3486 b c, aux_eq_lem_10867 b c, aux_le_lem_9282 c b]

private theorem aux_le_lem_1899 {L : Type*} [Lattice L] [AuxStruct315 L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ aux_decl_247 a b := by
  linarith [aux_le_lem_7259 a b c, aux_sym_7315 h, aux_eq_lem_3486 a b, aux_le_lem_9282 b a]

theorem aux_lem_3718 (S : M.Sub Unit) : auxDef_10640 Λ fun _ => S := fun ε hε =>
  ⟨0, AuxNs4727.const S, (AuxNs4727.aux_eq_zero_lem_212 S).1, fun s => by simp [AuxNs4727.at, AuxNs4727.aux_eq_lem_3140, aux_sym_5233, hε.le]⟩

theorem aux_lem_25534 : StrictMono (aux_sym_8690.aux_sym_332 : aux_sym_8690 Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (aux_sym_8690.ext fun s => aux_eq_lem_1841 (hle s) ?_)
  · simpa only [aux_sym_4922] using aux_sym_5520 (hle OnePoint.infty)
  · rw [aux_sym_4922, aux_sym_4922, he]

theorem of_tendsto_nhds_lem_29 {g : OnePoint K → M.Sub Unit} {a : ℕ → aux_sym_8690 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (g s))))
    (h : ∀ n s, aux_decl_247 (g s) ((a n).1 s) = |val (g s) - (a n).aux_sym_332|) : auxDef_10640 Λ g := by
  have aux_sym_6589 : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine aux_lem_29095 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, aux_sym_6589, abs_sub_comm]; exact hn'.le⟩

theorem aux_lem_20438 (a : ℕ → aux_sym_8690 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 b.aux_sym_332) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [aux_sym_4922] using
      aux_sym_7861.tendsto_nhds_lem_146 (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : aux_sym_8690 Λ M := ⟨g, of_tendsto_nhds_lem_29 lim fun n s => by
    rw [aux_eq_lem_10867, aux_eq_lem_3923 (le n s), aux_sym_4922,
      abs_of_nonneg (sub_nonneg.2 (aux_sym_4922 (a n) s ▸ aux_sym_5520 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, aux_sym_4922 b OnePoint.infty ▸ lim _⟩

theorem tendsto_nhds_le_lem_18 (a : ℕ → aux_sym_8690 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 b.aux_sym_332) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [aux_sym_4922] using
      aux_sym_7861.tendsto_nhds_lem_204 (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : aux_sym_8690 Λ M := ⟨g, of_tendsto_nhds_lem_29 lim fun n s => by
    rw [aux_eq_lem_3923 (le n s), aux_sym_4922, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (aux_sym_4922 (a n) s ▸ aux_sym_5520 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, aux_sym_4922 b OnePoint.infty ▸ lim _⟩

theorem tendsto_nhds_lem_150 {c : aux_sym_8690 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => aux_decl_247 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.aux_sym_332) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← aux_sym_4922 c s, abs_sub_comm]
  exact aux_le_lem_3476 _ _

variable [Infinite K]

section submoduleLinIndepDef_2
variable {𝔞 𝔟 : AuxNs4727 M} (ha : 𝔞.AuxNs586) (hb : 𝔟.AuxNs586) (f : ℕ)
include ha hb

theorem tendsto_nhds_lem_17 :
    Tendsto (fun s => aux_decl_247 ((𝔞.aux_decl_208 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, aux_decl_247 ((𝔞.aux_decl_208 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.aux_decl_208 𝔟).aux_sym_332 := fun s => by
    have hle : (𝔞.aux_decl_208 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun e => inf_le_left) _)
        (AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun e => inf_le_right) _)
    rw [aux_eq_lem_3923 hle, aux_eq_lem_13133]
  simp only [e]
  simpa using (tendsto_nhds_lem_94 ha hb f).sub_const (𝔞.aux_decl_208 𝔟).aux_sym_332

theorem tendsto_nhds_lem_76 :
    Tendsto (fun s => aux_decl_247 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, aux_decl_247 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.aux_decl_208 𝔟).aux_sym_332 := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.aux_decl_351 𝔟).at Λ f s :=
      sup_le (AuxNs4727.aux_le_lem_53 AuxNs4727.aux_le_lem_2772 _) (AuxNs4727.aux_le_lem_53 AuxNs4727.aux_le_lem_9201 _)
    rw [aux_eq_lem_10867, aux_eq_lem_3923 hle]
    linarith [AuxStruct315.aux_sym_4634 (𝔞.at Λ f s) (𝔟.at Λ f s), aux_eq_lem_13133 (Λ := Λ) (𝔞.aux_decl_351 𝔟) f s,
      aux_eq_lem_13133 (Λ := Λ) 𝔞 f s, aux_eq_lem_13133 (Λ := Λ) 𝔟 f s, AuxNs4727.aux_eq_lem_5290 ha hb]
  simp only [e]
  simpa using (tendsto_nhds_lem_94 ha hb f).sub_const (𝔞.aux_decl_208 𝔟).aux_sym_332
end submoduleLinIndepDef_2

theorem tendsto_nhds_exists_lem_20 (x y : aux_sym_8690 Λ M) : ∃ m : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine aux_lem_9777 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := aux_exists_lem_287 x y (by positivity : 0 < ε / 3)
  refine ⟨aux_sym_8690.gen Λ f _ (ha.aux_decl_208 hb), ?_⟩
  filter_upwards [(tendsto_nhds_lem_17 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show aux_decl_247 ((𝔞.aux_decl_208 𝔟).at Λ f s) _ ≤ ε
  linarith [aux_le_lem_7107 ((𝔞.aux_decl_208 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    aux_le_lem_6183 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), aux_eq_lem_10867 (x.1 s) (𝔞.at Λ f s),
    aux_eq_lem_10867 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem aux_lem_32668 (x y : aux_sym_8690 Λ M) : ∃ j : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine aux_lem_9777 fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := aux_exists_lem_287 x y (by positivity : 0 < ε / 3)
  refine ⟨aux_sym_8690.gen Λ f _ (ha.aux_decl_351 hb), ?_⟩
  filter_upwards [(tendsto_nhds_lem_76 (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show aux_decl_247 ((𝔞.aux_decl_351 𝔟).at Λ f s) _ ≤ ε
  linarith [aux_le_lem_7107 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    aux_le_lem_7228 (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), aux_eq_lem_10867 (x.1 s) (𝔞.at Λ f s),
    aux_eq_lem_10867 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem of_tendsto_nhds_lem_25 {x y m : aux_sym_8690 Λ M} (h : Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := le_of_tendsto_nhds_lem_21 h fun s => aux_le_lem_1899 _ inf_le_left
  have hy : m ≤ y := le_of_tendsto_nhds_lem_21 h fun s => aux_le_lem_1899 _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_tendsto_nhds_lem_21 h fun s => ?_⟩
  exact aux_le_lem_6214 _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem of_tendsto_nhds_lem_2 {x y j : aux_sym_8690 Λ M} (h : Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := le_of_tendsto_nhds_lem_21 h fun s => aux_le_lem_6214 _ le_sup_left
  have hy : y ≤ j := le_of_tendsto_nhds_lem_21 h fun s => aux_le_lem_6214 _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_tendsto_nhds_lem_21 h fun s => ?_⟩
  exact aux_le_lem_1899 _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem tendsto_nhds_lem_309 {x y m : aux_sym_8690 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := tendsto_nhds_exists_lem_20 x y
  rwa [h.unique (of_tendsto_nhds_lem_25 hm')]

theorem tendsto_nhds_lem_127 {x y j : aux_sym_8690 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := aux_lem_32668 x y
  rwa [h.unique (of_tendsto_nhds_lem_2 hj')]

theorem aux_eq_lem_15020 {x y j m : aux_sym_8690 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.aux_sym_332 + m.aux_sym_332 = x.aux_sym_332 + y.aux_sym_332 := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((tendsto_nhds_lem_150 (tendsto_nhds_lem_127 hj)).add
    (tendsto_nhds_lem_150 (tendsto_nhds_lem_309 hm))) ?_
  simp only [AuxStruct315.aux_sym_4634, aux_sym_4922]
  exact tendsto_const_nhds

theorem aux_lem_298 (S : Set (aux_sym_8690 Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (aux_sym_8690 Λ M) :=
    { (inferInstance : PartialOrder (aux_sym_8690 Λ M)) with
      sup := fun x y => (aux_lem_32668 x y).choose
      inf := fun x y => (tendsto_nhds_exists_lem_20 x y).choose
      le_sup_left := fun x y => (of_tendsto_nhds_lem_2 (aux_lem_32668 x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (of_tendsto_nhds_lem_2 (aux_lem_32668 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (of_tendsto_nhds_lem_2 (aux_lem_32668 x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (of_tendsto_nhds_lem_25 (tendsto_nhds_exists_lem_20 x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (of_tendsto_nhds_lem_25 (tendsto_nhds_exists_lem_20 x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (of_tendsto_nhds_lem_25 (tendsto_nhds_exists_lem_20 y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : AuxStruct315 (aux_sym_8690 Λ M) := ⟨aux_sym_8690.aux_sym_332,
    fun a b => aux_eq_lem_15020 (of_tendsto_nhds_lem_2 (aux_lem_32668 a b).choose_spec)
      (of_tendsto_nhds_lem_25 (tendsto_nhds_exists_lem_20 a b).choose_spec),
    aux_lem_25534, fun a h _ => aux_lem_20438 a h, fun a h _ => tendsto_nhds_le_lem_18 a h⟩
  let _ : BoundedOrder (aux_sym_8690 Λ M) :=
    { top := ⟨_, aux_lem_3718 ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, aux_lem_3718 ⊥⟩, bot_le := fun _ _ => bot_le }
  exact AuxStruct315.aux_exists_lem_511 S

end AuxNs1795
end aux_sym_10033
end aux_sym_4249
