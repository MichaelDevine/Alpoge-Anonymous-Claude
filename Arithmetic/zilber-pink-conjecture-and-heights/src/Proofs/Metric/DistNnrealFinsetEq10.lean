module

public import Proofs.Measure.MeasureFilterDist28

import Proofs.Topology.SubgroupFilterDistLe

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_4249.aux_sym_1256.DistNnrealNs3

open aux_sym_10020 AuxNs355

section Cone

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' m m' u x y : X}

theorem eq_of_nnreal_lem_138 (h : n ⊞₂ n' = 0) (hu : aux_sym_5591 n n' u) (hx : aux_sym_5591 n n' x) (θ : ℝ≥0) :
    aux_sym_6129 (u ⊞₂ θ • n') x = aux_sym_6129 u x - θ * aux_sym_6129 n x := by
  have hx' : aux_sym_6129 x n + aux_sym_6129 x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [aux_sym_7494]; exact aux_lem_20007 h θ
  rw [aux_sym_876, aux_sym_5591.aux_lem_27896 h2 (hu.symm.aux_lem_238 θ) (hx.symm.aux_lem_238 θ), eq_of_nnreal_lem_359,
    aux_sym_876 x u, aux_sym_876 n x]
  linear_combination (θ : ℝ) * hx'

theorem aux_eq_lem_9461 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y)
    (hx' : aux_sym_5591 m m' x) (hy' : aux_sym_5591 m m' y) (hn : aux_sym_5591 m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [aux_sym_7494 x y, aux_sym_5591.aux_lem_58 h hy hx, aux_sym_7494]
  rw [← aux_sym_5591.aux_lem_58 h' (aux_sym_5591.box h' hx' hy') hn, e, aux_sym_5591.aux_lem_58 h' (aux_sym_5591.box h' hx' hn) hy']

end Cone

variable {I J : Finset aux_sym_247}

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  aux_sym_1069.of_finset_lem_354 I

theorem aux_lem_31701 (h : I ⊆ J) : auxDef_10189 (aux_sym_9859 I) (aux_sym_9859 J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem of_finset_lem_162 (I J : Finset aux_sym_247) : auxDef_10189 (aux_sym_9859 (I ∪ J)) (aux_sym_352 (aux_sym_9859 I) (aux_sym_9859 J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem aux_lem_27302 (I J : Finset aux_sym_247) : auxDef_10189 (aux_sym_352 (aux_sym_9859 I) (aux_sym_9859 J)) (aux_sym_9859 (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem aux_lem_4118 {Γ : Type} {Z : aux_sym_1797 → Γ} (h : DependsOn Z (I : Set aux_sym_247)) :
    auxDef_10189 Z (aux_sym_9859 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : AuxStruct53 K}

private theorem of_finset_lem_317 (I : Finset aux_sym_247) : (aux_sym_1917.aux_sym_8411 (⊤ : aux_sym_384 aux_sym_247) I).AuxNs6217 I := by
  classical exact aux_sym_1917.aux_lem_19386 le_top

theorem of_finset_lem_296 (I : Finset aux_sym_247) : AuxNs6681 I (finsetDef_215 W I) := of_finset_lem_247 (of_finset_lem_317 I)

theorem of_finset_lem_215 (I : Finset aux_sym_247) : AuxNs3846 (finsetDef_215 W I) := aux_lem_3602 ⟨I, of_finset_lem_317 I⟩

theorem aux_eq_lem_5839 {g : auxDef_4947} (hg : Renaming g.1 I) : g • finsetDef_215 W I = finsetDef_215 W I := by
  classical
  rw [finsetDef_215, aux_eq_lem_8788 g ⟨I, of_finset_lem_317 I⟩]
  congr 1; funext t; simp only [aux_sym_1917.move, aux_sym_1917.aux_sym_8411]; split_ifs
  exacts [by ext a b; unfold aux_sym_384.move; simp, by rw [top_inf_eq]; exact hg.eq_of_finset_lem_403.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem aux_lem_10161 (h : AuxNs6681 I x) : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x :=
  (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 (of_finset_lem_244 I)).mp (AuxNs6681.aux_sym_10934 h)

theorem aux_lem_24275 (h : AuxNs6681 J x) (hd : Disjoint I J) : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x :=
  (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 (of_finset_lem_244 I)).mp fun a => aux_lem_19155 (AuxNs6681.aux_sym_90 h hd a)

omit [W.IsDense] in
private theorem aux_lem_6013 {x : W.M.F} (hx : aux_sym_34 (aux_sym_9859 I) x) : AuxNs6681 I x :=
  fun g _ hg hd' => hx g (Renaming.eq_of_finset_lem_117 hg hd'.symm (of_finset_lem_354 _))

private theorem le_of_nnreal_lem_169 (hd : Disjoint I J) {u x : W.M.F} (hu : AuxNs6681 I u)
    (hx : AuxNs6681 I x) (θ : ℝ≥0) :
    aux_sym_6129 (box u (θ • finsetDef_215 W I)) x ≤ aux_sym_6129 (box u (θ • finsetDef_215 W (I ∪ J))) x := by
  have e := eq_of_nnreal_lem_138 (of_finset_lem_244 I) (aux_lem_10161 hu) (aux_lem_10161 hx) θ
  have aux_sym_5952 : aux_sym_6129 x (finsetDef_215 W J) = 0 := by
    rw [aux_sym_876]; exact eq_zero_of_finset_lem_24 hd.symm (of_finset_lem_215 J) (of_finset_lem_296 J) hx
  have aux_sym_5649 : aux_sym_6129 x (aux_sym_9505 W (aux_sym_9859 I)) + aux_sym_6129 x (finsetDef_215 W I) = 0 := aux_lem_10161 hx
  have aux_sym_8407 := aux_lem_27896 x u (θ • finsetDef_215 W (I ∪ J))
  have aux_sym_6691 := mul_le_mul_of_nonneg_left (aux_lem_27896 x (finsetDef_215 W I) (finsetDef_215 W J)) θ.coe_nonneg
  rw [aux_eq_lem_14066 hd, eq_of_nnreal_lem_359] at aux_sym_8407
  rw [aux_eq_lem_14066 hd, e, aux_sym_876 (box _ _), aux_sym_876 u, aux_sym_876 (aux_sym_9505 W (aux_sym_9859 I))]
  nlinarith

private theorem le_of_nnreal_lem_125 (hd : Disjoint I J) {u x : W.M.F} (hu : AuxNs6681 I u)
    (hx : aux_sym_34 (aux_sym_9859 (I ∪ J)) x) (θ : ℝ≥0) :
    aux_sym_6129 (box u (θ • finsetDef_215 W (I ∪ J))) x ≤ aux_sym_6129 (box u (θ • finsetDef_215 W I)) x := by
  have hxo : AuxNs6681 (I ∪ J) x := aux_lem_6013 hx
  have e := eq_of_nnreal_lem_138 (of_finset_lem_244 (I ∪ J))
    (aux_lem_10161 fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (aux_lem_10161 hxo) θ
  have aux_sym_5649 : aux_sym_6129 x (aux_sym_9505 W (aux_sym_9859 (I ∪ J))) + aux_sym_6129 x (finsetDef_215 W (I ∪ J)) = 0 := aux_lem_10161 hxo
  have hpos : 0 ≤ aux_sym_6129 (aux_sym_9505 W (aux_sym_9859 J)) x :=
    aux_le_lem_4315 aux_lem_8376 aux_lem_10197 (of_finset_lem_335 J) (aux_sym_34.aux_lem_32935 hx (aux_sym_1069.of_finset_lem_390 _))
  have aux_sym_8407 := aux_lem_27896 x u (θ • finsetDef_215 W I)
  have aux_sym_6691 := aux_lem_27896 x (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W (I ∪ J))
  rw [← aux_eq_lem_14088 hd] at aux_sym_6691
  rw [eq_of_nnreal_lem_359] at aux_sym_8407
  have aux_sym_5404 := mul_le_mul_of_nonneg_left aux_sym_6691 θ.coe_nonneg
  have aux_sym_9087 : 0 ≤ (θ : ℝ) * aux_sym_6129 x (aux_sym_9505 W (aux_sym_9859 J)) := mul_nonneg θ.coe_nonneg (by rwa [aux_sym_876])
  rw [e, aux_sym_876 (box _ _), aux_sym_876 u, aux_sym_876 (aux_sym_9505 W (aux_sym_9859 (I ∪ J)))]
  nlinarith

theorem aux_lem_24870 (hd : Disjoint I J) (hu : AuxNs6681 I u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 (I ∪ J)) (u ⊞₂ θ • finsetDef_215 W (I ∪ J)) = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  obtain ⟨c₁, k₁⟩ : AuxNs5943 {y : W.M.F | aux_sym_34 (aux_sym_9859 I) y} ∧ IsClosed _ := aux_eq_lem_13789 _
  obtain ⟨c₂, k₂⟩ : AuxNs5943 {y : W.M.F | aux_sym_34 (aux_sym_9859 (I ∪ J)) y} ∧ IsClosed _ := aux_eq_lem_13789 _
  obtain ⟨aux_sym_9065, h_step_24209⟩ := of_finset_lem_31 (X := W.M.F) I
  set aux_sym_8230 := box u (θ • finsetDef_215 W I)
  have pc := dist_le_lem_121 c₂ k₂ (box u (θ • finsetDef_215 W (I ∪ J)))
  have pc₁ := dist_le_lem_121 c₁ k₁ aux_sym_8230
  change proj {y : W.M.F | aux_sym_34 (aux_sym_9859 (I ∪ J)) y} _ = proj {y | aux_sym_34 (aux_sym_9859 I) y} aux_sym_8230
  set p := proj {y : W.M.F | aux_sym_34 (aux_sym_9859 (I ∪ J)) y} _
  set p₁ := proj {y | aux_sym_34 (aux_sym_9859 I) y} aux_sym_8230
  have hp₁ : aux_sym_34 (aux_sym_9859 (I ∪ J)) p₁ := aux_sym_34.mono pc₁.1 (aux_lem_31701 Finset.subset_union_left)
  have hq : proj {y | AuxNs6681 I y} p = proj {y | aux_sym_34 (aux_sym_9859 I) y} p :=
    eq_of_finset_lem_78 hd (of_finset_lem_354 I) (of_finset_lem_354 J) (aux_sym_34.mono pc.1 (of_finset_lem_162 I J))
  have aux_sym_1102 := dist_le_lem_121 aux_sym_9065 h_step_24209 p
  have hsq := AuxNs6234.dist_eq_lem_30 aux_sym_9065 h_step_24209 p
  rw [hq] at aux_sym_1102 hsq
  set q := proj {y | aux_sym_34 (aux_sym_9859 I) y} p
  have s1 := le_of_nnreal_lem_125 hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := aux_sym_1102.2.2.1 aux_sym_8230 (aux_sym_9065.box _ hu _ (aux_sym_9065.smul θ _ (of_finset_lem_296 I)))
  have aux_sym_7098 := pc₁.2.2.1 q (dist_le_lem_121 c₁ k₁ p).1
  have aux_sym_9858 := dist_le_lem_38 p₁ 0 q 0
  simp only [aux_eq_zero_lem_1076, aux_eq_zero_lem_235, sub_zero, add_zero] at aux_sym_9858
  change aux_sym_6129 p₁ q ≤ aux_sym_2804 p₁ * aux_sym_2804 q at aux_sym_9858
  have h_step_5795 : AuxNs6681 I p₁ := of_finset_lem_159 (of_finset_lem_354 I) aux_sym_8230
  have t1 := le_of_nnreal_lem_169 hd hu h_step_5795 θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [aux_sym_876 p aux_sym_8230, aux_sym_876 q aux_sym_8230] at s2
  have hqp : aux_sym_2804 q ≤ aux_sym_2804 p := by nlinarith [sq_nonneg (dist p q), aux_sym_6881 q, aux_sym_6881 p]
  have hpp : aux_sym_2804 p ≤ aux_sym_2804 p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (aux_sym_6881 p₁), aux_sym_6881 p, aux_sym_6881 p₁]
  have aux_sym_5488 : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [dist_lem p p₁, mul_le_mul hpp hpp (aux_sym_6881 p) (aux_sym_6881 p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm aux_sym_5488 (sq_nonneg _)))

theorem eq_of_nnreal_lem_183 (h : I ⊆ J) (hu : AuxNs6681 I u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 J) (u ⊞₂ θ • finsetDef_215 W J) = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  have e := aux_lem_24870 (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem eq_of_nnreal_lem_251 (hI : AuxNs6681 I u) (aux_sym_5952 : AuxNs6681 J u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) = aux_decl_921 (aux_sym_9859 J) (u ⊞₂ θ • finsetDef_215 W J) :=
  (eq_of_nnreal_lem_183 Finset.subset_union_left hI θ).symm.trans (eq_of_nnreal_lem_183 Finset.subset_union_right aux_sym_5952 θ)

theorem eq_of_nnreal_lem_346 (hd : Disjoint I J) {u₁ aux_sym_2424 : W.M.F} (h₁ : AuxNs6681 I u₁) (h₂ : AuxNs6681 J aux_sym_2424)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ aux_sym_2424) ⊞₂ θ • finsetDef_215 W (I ∪ J) = (u₁ ⊞₂ θ • finsetDef_215 W I) ⊞₂ (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J) := by
  have o (I : Finset aux_sym_247) : box (θ • finsetDef_215 W I) (θ • aux_sym_9505 W (aux_sym_9859 I)) = 0 := by
    rw [aux_sym_7494]; exact aux_lem_20007 (of_finset_lem_244 I) θ
  have hn := (aux_lem_24275 (of_finset_lem_296 (W := W) I) hd.symm).smul θ
  rw [aux_eq_lem_14066 hd, aux_sym_7451]
  exact aux_eq_lem_9461 (o I) (o J) ((aux_lem_10161 h₁).symm.aux_lem_238 θ) ((aux_lem_24275 h₂ hd).symm.aux_lem_238 θ)
    ((aux_lem_24275 h₁ hd.symm).symm.aux_lem_238 θ) ((aux_lem_10161 h₂).symm.aux_lem_238 θ) (hn.symm.aux_lem_238 θ)

theorem dist_le_of_nnreal_lem_39 (hd : Disjoint I J) {u₁ aux_sym_2424 : W.M.F} (h₁ : AuxNs6681 I u₁) (h₂ : AuxNs6681 J aux_sym_2424)
    (θ : ℝ≥0) (n₁ : AuxNs3846 u₁) (n₁' : AuxNs3846 (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I))) :
    dist (aux_decl_921 (aux_sym_9859 (I ∪ J)) ((u₁ ⊞₂ aux_sym_2424) ⊞₂ θ • finsetDef_215 W (I ∪ J)))
        (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I) ⊞₂ aux_decl_921 (aux_sym_9859 J) (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • finsetDef_215 W I) (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I)) *
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 (aux_sym_9859 J) (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J))) := by
  have hloc := aux_sym_1069.of_finset_lem_390 I
  rw [eq_of_nnreal_lem_346 hd h₁ h₂ θ, aux_eq_lem_9214 (of_finset_lem_162 I J) (aux_lem_27302 I J)]
  exact dist_le_of_finset_lem_10 hd (of_finset_lem_354 I) (of_finset_lem_354 J)
    ((of_finset_lem_31 I).1.box _ h₁ _ ((of_finset_lem_31 I).1.smul θ _ (of_finset_lem_296 I)))
    ((of_finset_lem_31 J).1.box _ h₂ _ ((of_finset_lem_31 J).1.smul θ _ (of_finset_lem_296 J)))
    (of_nnreal_lem_262 (of_finset_lem_244 I) ⟨aux_lem_13361 hloc, I, aux_lem_6013 (aux_sym_9660 hloc)⟩
      ⟨of_finset_lem_215 I, I, of_finset_lem_296 I⟩ n₁ (AuxNs6681.aux_sym_10934 h₁) θ).2 n₁'

end aux_sym_4249.aux_sym_1256.DistNnrealNs3
