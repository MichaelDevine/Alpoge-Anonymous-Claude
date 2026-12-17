module

public import Proofs.Topology.TendstoEventuallyNhdsEq

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs1795
open AuxStruct315
variable {K : Type} [Field K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_lem_3718 (S : M.Sub Unit) : auxDef_10640 Λ fun _ => S := by
  have e : (AuxNs4727.const S).at Λ 0 = fun _ => S := funext fun s => AuxNs4727.aux_eq_lem_3140 S _
  exact e ▸ aux_sym_8690.aux_lem_24039 (AuxNs4727.aux_eq_zero_lem_212 S).1 0

theorem aux_lem_25534 : StrictMono (aux_sym_8690.aux_sym_332 : aux_sym_8690 Λ M → ℝ) := fun x y h => by
  have hle : x.aux_sym_332 ≤ y.aux_sym_332 := aux_sym_5520 (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (aux_sym_8690.ext fun s => aux_eq_lem_1841 (h.le s) ?_)
  rw [aux_sym_4922, aux_sym_4922, e]

theorem of_tendsto_nhds_lem_29 {g : OnePoint K → M.Sub Unit} {a : ℕ → aux_sym_8690 Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (g s))))
    (h : ∀ n s, aux_decl_247 (g s) ((a n).1 s) = |val (g s) - (a n).aux_sym_332|) : auxDef_10640 Λ g := aux_lem_29095 fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).aux_sym_332|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem aux_lem_20438 (a : ℕ → aux_sym_8690 Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 b.aux_sym_332) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [aux_sym_4922] using aux_sym_7861.tendsto_nhds_lem_146 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, of_tendsto_nhds_lem_29 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [aux_eq_lem_10867, aux_eq_lem_3923 (le n s), ← aux_sym_4922 (a n) s, abs_of_nonneg (sub_nonneg.2 (aux_sym_5520 (le n s)))]

theorem tendsto_nhds_le_lem_18 (a : ℕ → aux_sym_8690 Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 b.aux_sym_332) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).aux_sym_332) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [aux_sym_4922] using aux_sym_7861.tendsto_nhds_lem_204 (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, of_tendsto_nhds_lem_29 lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [aux_eq_lem_3923 (le n s), ← aux_sym_4922 (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (aux_sym_5520 (le n s)))]

theorem tendsto_nhds_lem_150 {c : aux_sym_8690 Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => aux_decl_247 (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.aux_sym_332) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← aux_sym_4922 c s]
    exact aux_le_lem_3476 _ _) h)

private theorem aux_le_lem_4192 {L : Type*} [Lattice L] [AuxStruct315 L] (a b : L) : rel a b ≤ aux_decl_247 a b := by
  linarith [aux_eq_lem_3486 a b, aux_le_lem_9282 b a]

variable [Infinite K]

section submoduleLinIndepDef_2
variable {𝔞 𝔟 : AuxNs4727 M} (ha : 𝔞.AuxNs586) (hb : 𝔟.AuxNs586) (f : ℕ)
include ha hb

theorem tendsto_nhds_lem_17 :
    Tendsto (fun s => aux_decl_247 ((𝔞.aux_decl_208 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.aux_decl_208 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_left) _) (AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_right) _)
  simpa only [aux_eq_lem_3923 (le _), aux_eq_lem_13133, sub_self] using
    (tendsto_nhds_lem_94 (Λ := Λ) ha hb f).sub_const (𝔞.aux_decl_208 𝔟).aux_sym_332

theorem tendsto_nhds_lem_76 :
    Tendsto (fun s => aux_decl_247 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.aux_decl_351 𝔟).at Λ f s := fun s =>
    sup_le (AuxNs4727.aux_le_lem_53 AuxNs4727.aux_le_lem_2772 _) (AuxNs4727.aux_le_lem_53 AuxNs4727.aux_le_lem_9201 _)
  have e : ∀ s, aux_decl_247 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.aux_decl_208 𝔟).aux_sym_332 := fun s => by
    have := aux_sym_4634 (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [aux_eq_lem_13133, aux_eq_lem_13133] at this
    rw [aux_eq_lem_10867, aux_eq_lem_3923 (le s), aux_eq_lem_13133]
    linarith [AuxNs4727.aux_eq_lem_5290 ha hb]
  simpa only [e, sub_self] using (tendsto_nhds_lem_94 (Λ := Λ) ha hb f).sub_const (𝔞.aux_decl_208 𝔟).aux_sym_332
end submoduleLinIndepDef_2

theorem tendsto_nhds_exists_lem_20 (x y : aux_sym_8690 Λ M) : ∃ m : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  aux_lem_9777 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := aux_exists_lem_287 x y (ε := ε / 3) (by positivity)
    refine ⟨aux_sym_8690.gen Λ f _ (ha.1.aux_decl_208 hb.1), ?_⟩
    filter_upwards [(tendsto_nhds_lem_17 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := aux_le_lem_7107 ((𝔞.aux_decl_208 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := aux_le_lem_6183 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [aux_eq_lem_10867] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem aux_lem_32668 (x y : aux_sym_8690 Λ M) : ∃ j : aux_sym_8690 Λ M, Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  aux_lem_9777 fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := aux_exists_lem_287 x y (ε := ε / 3) (by positivity)
    refine ⟨aux_sym_8690.gen Λ f _ (ha.1.aux_decl_351 hb.1), ?_⟩
    filter_upwards [(tendsto_nhds_lem_76 (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := aux_le_lem_7107 ((𝔞.aux_decl_351 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := aux_le_lem_7228 (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [aux_eq_lem_10867] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem of_tendsto_nhds_lem_25 {x y m : aux_sym_8690 Λ M} (h : Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => le_of_tendsto_nhds_lem_21 h fun s => (aux_le_lem_9646 _ ?_).trans (aux_le_lem_4192 _ _),
    fun w hw => le_of_tendsto_nhds_lem_21 h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [aux_eq_lem_10867]
    exact (aux_le_lem_5168 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (aux_le_lem_4192 _ _)

theorem of_tendsto_nhds_lem_2 {x y j : aux_sym_8690 Λ M} (h : Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => le_of_tendsto_nhds_lem_21 h fun s => ?_,
    fun w hw => le_of_tendsto_nhds_lem_21 h fun s => (aux_le_lem_9646 _ ?_).trans (aux_le_lem_4192 _ _)⟩
  · rw [aux_eq_lem_10867]
    refine (aux_le_lem_5168 ?_ _).trans (aux_le_lem_4192 _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem tendsto_nhds_lem_309 {x y m : aux_sym_8690 Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => aux_decl_247 (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := tendsto_nhds_exists_lem_20 x y
  rwa [h.unique (of_tendsto_nhds_lem_25 hm)]

theorem tendsto_nhds_lem_127 {x y j : aux_sym_8690 Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => aux_decl_247 (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := aux_lem_32668 x y
  rwa [h.unique (of_tendsto_nhds_lem_2 hj)]

theorem aux_eq_lem_15020 {x y j m : aux_sym_8690 Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.aux_sym_332 + m.aux_sym_332 = x.aux_sym_332 + y.aux_sym_332 := by
  have h := (tendsto_nhds_lem_150 (tendsto_nhds_lem_127 hj)).add (tendsto_nhds_lem_150 (tendsto_nhds_lem_309 hm))
  simp only [aux_sym_4634, aux_sym_4922] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem aux_lem_298 (S : Set (aux_sym_8690 Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : aux_sym_8690 Λ M => (aux_lem_32668 x y).imp fun _ => of_tendsto_nhds_lem_2
  choose m hm using fun x y : aux_sym_8690 Λ M => (tendsto_nhds_exists_lem_20 x y).imp fun _ => of_tendsto_nhds_lem_25
  let : Lattice (aux_sym_8690 Λ M) :=
    { (inferInstance : PartialOrder (aux_sym_8690 Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (aux_sym_8690 Λ M) :=
    { top := ⟨_, aux_lem_3718 ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, aux_lem_3718 ⊥⟩, bot_le := fun _ _ => bot_le }
  let : AuxStruct315 (aux_sym_8690 Λ M) :=
    ⟨aux_sym_8690.aux_sym_332, fun x y => aux_eq_lem_15020 (hj x y) (hm x y), aux_lem_25534, fun a h _ => aux_lem_20438 a h, fun a h _ => tendsto_nhds_le_lem_18 a h⟩
  exact aux_exists_lem_511 S

end AuxNs1795
end aux_sym_10033
end aux_sym_4249
