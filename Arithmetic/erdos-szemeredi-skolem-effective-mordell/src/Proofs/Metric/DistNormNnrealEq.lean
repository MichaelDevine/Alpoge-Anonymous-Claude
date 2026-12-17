module

public import Proofs.Measure.MeasureFilterDist10
import Proofs.Topology.SubgroupFilterContinuousLe

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.DistNnrealNs3
open aux_sym_10020 AuxNs355

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' m m' u x y : X}

theorem eq_of_nnreal_lem_138 (h : n ⊞₂ n' = 0) (hu : aux_sym_5591 n n' u) (hx : aux_sym_5591 n n' x) (θ : ℝ≥0) :
    aux_sym_6129 (u ⊞₂ θ • n') x = aux_sym_6129 u x - θ * aux_sym_6129 n x := by
  have e : aux_sym_6129 x n + aux_sym_6129 x n' = 0 := hx
  rw [aux_sym_876, aux_sym_5591.aux_lem_27896 (aux_lem_20007 ((aux_sym_7494 n' n).trans h) θ) (hu.symm.aux_lem_238 θ) (hx.symm.aux_lem_238 θ),
    eq_of_nnreal_lem_359, aux_sym_876 u, aux_sym_876 n, eq_neg_of_add_eq_zero_right e]
  ring

theorem aux_eq_lem_9461 (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) (hx' : aux_sym_5591 m m' x)
    (hy' : aux_sym_5591 m m' y) (hn : aux_sym_5591 m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← aux_sym_5591.aux_lem_58 h' (hx'.box h' hy') hn, ← aux_sym_5591.aux_lem_58 h' (hx'.box h' hn) hy', aux_sym_7494 x y, aux_sym_5591.aux_lem_58 h hy hx,
    aux_sym_7494 y]
end Cone

variable {I J : Finset aux_sym_247}

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) := iff_of_finset_lem_54.2 le_rfl
theorem aux_lem_31701 (h : I ⊆ J) : auxDef_10189 (aux_sym_9859 I) (aux_sym_9859 J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem of_finset_lem_162 (I J : Finset aux_sym_247) : auxDef_10189 (aux_sym_9859 (I ∪ J)) (aux_sym_352 (aux_sym_9859 I) (aux_sym_9859 J)) := fun _ _ e =>
  (eq_of_finset_lem_153 I J).ge (show (aux_sym_3124 I ⊓ aux_sym_3124 J) _ _ from Prod.ext_iff.1 e)
theorem aux_lem_27302 (I J : Finset aux_sym_247) : auxDef_10189 (aux_sym_352 (aux_sym_9859 I) (aux_sym_9859 J)) (aux_sym_9859 (I ∪ J)) := fun _ _ e =>
  Prod.ext (aux_lem_31701 Finset.subset_union_left _ _ e) (aux_lem_31701 Finset.subset_union_right _ _ e)
theorem aux_lem_4118 {Γ : Type} {Z : aux_sym_1797 → Γ} (h : DependsOn Z (I : Set aux_sym_247)) : auxDef_10189 Z (aux_sym_9859 I) :=
  fun _ _ e => iff_of_finset_lem_54.1 h e

variable {K : Type} [Field K] {W : AuxStruct53 K}

theorem of_finset_lem_296 (I : Finset aux_sym_247) : AuxNs6681 I (finsetDef_215 W I) := of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top)
theorem of_finset_lem_215 (I : Finset aux_sym_247) : AuxNs3846 (finsetDef_215 W I) := aux_lem_3602 ⟨I, aux_sym_1917.aux_lem_19386 le_top⟩
theorem aux_eq_lem_5839 {g : auxDef_4947} (hg : Renaming g.1 I) : g • finsetDef_215 W I = finsetDef_215 W I :=
  (aux_sym_788.aux_eq_lem_13221 (B := ⟨g, I⟩) (B' := aux_sym_788.aux_decl_51 I) hg.eq_of_finset_lem_403.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem aux_lem_10161 (h : AuxNs6681 I x) : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x := (of_finset_lem_244 I).aux_iff_lem_232.1 h.aux_sym_10934
theorem aux_lem_24275 (h : AuxNs6681 J x) (hd : Disjoint I J) : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) x :=
  (of_finset_lem_244 I).aux_iff_lem_232.1 fun t => aux_lem_19155 (h.aux_sym_90 hd t)

private theorem le_of_nnreal_lem_148 (hd : Disjoint I J) (hu : AuxNs6681 I u) (hx : aux_sym_34 (aux_sym_9859 (I ∪ J)) x) (θ : ℝ≥0) :
    aux_sym_6129 (u ⊞₂ θ • finsetDef_215 W (I ∪ J)) x ≤ aux_sym_6129 (u ⊞₂ θ • finsetDef_215 W I) x := by
  have aux_sym_3843 := aux_lem_10161 (hx.aux_sym_7447 (of_finset_lem_354 _))
  have level : aux_sym_6129 x (aux_sym_9505 W (aux_sym_9859 (I ∪ J))) + aux_sym_6129 x (finsetDef_215 W (I ∪ J)) = 0 := aux_sym_3843
  have split := aux_lem_27896 x (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W (I ∪ J))
  have pos := aux_le_lem_4315 aux_lem_8376 aux_lem_10197 (of_finset_lem_335 J) (show AuxNs3134 x from ⟨_, hx⟩)
  have low := aux_lem_27896 x u (θ • finsetDef_215 W I)
  rw [← aux_eq_lem_14088 hd, aux_sym_876 x (aux_sym_9505 W (aux_sym_9859 J))] at split
  rw [eq_of_nnreal_lem_359, aux_sym_876 x (_ ⊞₂ _), aux_sym_876 x u] at low
  rw [eq_of_nnreal_lem_138 (of_finset_lem_244 _) (aux_lem_10161 (hu.mono Finset.subset_union_left)) aux_sym_3843, aux_sym_876 (aux_sym_9505 W _) x]
  nlinarith [θ.coe_nonneg]

private theorem le_of_nnreal_lem_46 (hd : Disjoint I J) (hu : AuxNs6681 I u) (hx : AuxNs6681 I x) (θ : ℝ≥0) :
    aux_sym_6129 (u ⊞₂ θ • finsetDef_215 W I) x ≤ aux_sym_6129 (u ⊞₂ θ • finsetDef_215 W (I ∪ J)) x := by
  have aux_sym_3843 := aux_lem_10161 hx
  have level : aux_sym_6129 x (aux_sym_9505 W (aux_sym_9859 I)) + aux_sym_6129 x (finsetDef_215 W I) = 0 := aux_sym_3843
  have split := aux_lem_27896 x (finsetDef_215 W I) (finsetDef_215 W J)
  have low := aux_lem_27896 x u (θ • finsetDef_215 W (I ∪ J))
  rw [← aux_eq_lem_14066 hd, aux_sym_876 x (finsetDef_215 W J), eq_zero_of_finset_lem_24 hd.symm (of_finset_lem_215 J) (of_finset_lem_296 J) hx] at split
  rw [eq_of_nnreal_lem_359, aux_sym_876 x (_ ⊞₂ _), aux_sym_876 x u] at low
  rw [eq_of_nnreal_lem_138 (of_finset_lem_244 _) (aux_lem_10161 hu) aux_sym_3843, aux_sym_876 (aux_sym_9505 W _) x]
  nlinarith [θ.coe_nonneg]

theorem aux_lem_24870 (hd : Disjoint I J) (hu : AuxNs6681 I u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 (I ∪ J)) (u ⊞₂ θ • finsetDef_215 W (I ∪ J)) = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  obtain ⟨cone, closed⟩ := aux_lem_5172 (X := W.M.F) (aux_sym_9859 (I ∪ J))
  obtain ⟨h_step_19235, h_step_43320⟩ := aux_lem_5172 (X := W.M.F) (aux_sym_9859 I)
  obtain ⟨mem, sq, -, -, aux_sym_3679⟩ := dist_le_lem_121 cone closed (u ⊞₂ θ • finsetDef_215 W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := dist_le_lem_121 h_step_19235 h_step_43320 (u ⊞₂ θ • finsetDef_215 W I)
  rw [aux_decl_921, aux_decl_921]
  set p := proj {y : W.M.F | aux_sym_34 (aux_sym_9859 (I ∪ J)) y} (u ⊞₂ θ • finsetDef_215 W (I ∪ J))
  set p₁ := proj {y : W.M.F | aux_sym_34 (aux_sym_9859 I) y} (u ⊞₂ θ • finsetDef_215 W I)
  have aux_sym_7739 : finsetDef_238 I p = aux_decl_921 (aux_sym_9859 I) p :=
    eq_of_finset_lem_78 hd (of_finset_lem_354 I) (of_finset_lem_354 J) (aux_sym_34.mono mem (of_finset_lem_162 I J))
  have avg : aux_sym_6129 p (u ⊞₂ θ • finsetDef_215 W I) ≤ aux_sym_6129 (finsetDef_238 I p) (u ⊞₂ θ • finsetDef_215 W I) :=
    (dist_le_lem_121 (of_finset_lem_31 I).1 (of_finset_lem_31 I).2 p).2.2.1 _
      ((of_finset_lem_31 I).1.box _ hu _ ((of_finset_lem_31 I).1.smul θ _ (of_finset_lem_296 I)))
  have down := le_of_nnreal_lem_148 hd hu mem θ
  have top := le₁ _ (dist_le_lem_121 h_step_19235 h_step_43320 p).1
  have cs := (le_abs_self _).trans (aux_le_lem_2748 p₁ (aux_decl_921 (aux_sym_9859 I) p))
  have short : aux_sym_2804 (aux_decl_921 (aux_sym_9859 I) p) ≤ aux_sym_2804 p := by
    have := AuxNs6234.dist_eq_lem_30 h_step_19235 h_step_43320 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (aux_sym_6881 _)
  rw [aux_sym_7739, aux_sym_876 p, aux_sym_876 (aux_decl_921 _ _)] at avg
  have norm : aux_sym_2804 p ^ 2 ≤ aux_sym_2804 p₁ * aux_sym_2804 p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (aux_sym_6881 _))))))
  have up := le_of_nnreal_lem_46 hd hu (aux_sym_34.aux_sym_7447 mem₁ (of_finset_lem_354 I)) θ
  have close := aux_sym_3679 p₁ (aux_sym_34.mono mem₁ (aux_lem_31701 Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (aux_sym_2804 p - aux_sym_2804 p₁)]

theorem eq_of_nnreal_lem_183 (h : I ⊆ J) (hu : AuxNs6681 I u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 J) (u ⊞₂ θ • finsetDef_215 W J) = aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) := by
  rw [← aux_lem_24870 (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem eq_of_nnreal_lem_251 (hI : AuxNs6681 I u) (aux_sym_5952 : AuxNs6681 J u) (θ : ℝ≥0) :
    aux_decl_921 (aux_sym_9859 I) (u ⊞₂ θ • finsetDef_215 W I) = aux_decl_921 (aux_sym_9859 J) (u ⊞₂ θ • finsetDef_215 W J) :=
  (eq_of_nnreal_lem_183 Finset.subset_union_left hI θ).symm.trans (eq_of_nnreal_lem_183 Finset.subset_union_right aux_sym_5952 θ)

theorem eq_of_nnreal_lem_346 (hd : Disjoint I J) {u₁ aux_sym_2424 : W.M.F} (h₁ : AuxNs6681 I u₁) (h₂ : AuxNs6681 J aux_sym_2424) (θ : ℝ≥0) :
    (u₁ ⊞₂ aux_sym_2424) ⊞₂ θ • finsetDef_215 W (I ∪ J) = (u₁ ⊞₂ θ • finsetDef_215 W I) ⊞₂ (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J) := by
  rw [aux_eq_lem_14066 hd, aux_sym_7451]
  exact aux_eq_lem_9461 (aux_lem_20007 (of_finset_lem_244 I).symm θ) (aux_lem_20007 (of_finset_lem_244 J).symm θ)
    ((aux_lem_10161 h₁).symm.aux_lem_238 θ) ((aux_lem_24275 h₂ hd).symm.aux_lem_238 θ) ((aux_lem_24275 h₁ hd.symm).symm.aux_lem_238 θ)
    ((aux_lem_10161 h₂).symm.aux_lem_238 θ) (((aux_lem_24275 (of_finset_lem_296 I) hd.symm).symm.smul θ).aux_lem_238 θ)

theorem dist_le_of_nnreal_lem_39 (hd : Disjoint I J) {u₁ aux_sym_2424 : W.M.F} (h₁ : AuxNs6681 I u₁) (h₂ : AuxNs6681 J aux_sym_2424) (θ : ℝ≥0)
    (n₁ : AuxNs3846 u₁) (n₁' : AuxNs3846 (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I))) :
    dist (aux_decl_921 (aux_sym_9859 (I ∪ J)) ((u₁ ⊞₂ aux_sym_2424) ⊞₂ θ • finsetDef_215 W (I ∪ J)))
        (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I) ⊞₂ aux_decl_921 (aux_sym_9859 J) (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • finsetDef_215 W I) (aux_decl_921 (aux_sym_9859 I) (u₁ ⊞₂ θ • finsetDef_215 W I)) *
        aux_sym_2804 (aux_sym_10645 (aux_decl_921 (aux_sym_9859 J) (aux_sym_2424 ⊞₂ θ • finsetDef_215 W J))) := by
  have on : ∀ {I : Finset aux_sym_247} {u : W.M.F}, AuxNs6681 I u → AuxNs6681 I (u ⊞₂ θ • finsetDef_215 W I) := fun {I _} hu =>
    (of_finset_lem_31 I).1.box _ hu _ ((of_finset_lem_31 I).1.smul θ _ (of_finset_lem_296 I))
  have loc := (of_finset_lem_335 I).1
  rw [eq_of_nnreal_lem_346 hd h₁ h₂, aux_eq_lem_9214 (of_finset_lem_162 I J) (aux_lem_27302 I J)]
  exact dist_le_of_finset_lem_10 hd (of_finset_lem_354 I) (of_finset_lem_354 J) (on h₁) (on h₂)
    (of_nnreal_lem_262 (of_finset_lem_244 I) ⟨aux_lem_13361 loc, (aux_sym_9660 loc).aux_sym_6757 loc⟩ ⟨of_finset_lem_215 I, I, of_finset_lem_296 I⟩ n₁ h₁.aux_sym_10934 θ).2 n₁'

end aux_sym_4249.aux_sym_1256.DistNnrealNs3
