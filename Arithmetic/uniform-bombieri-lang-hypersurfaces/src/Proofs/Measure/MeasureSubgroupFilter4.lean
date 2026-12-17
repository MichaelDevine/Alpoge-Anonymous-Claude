module

public import Proofs.Measure.MeasureFilterDistExists2
public import Proofs.Measure.MeasureFilterDistEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

section AuxNs5963
variable {I J : Finset aux_sym_247}
private theorem of_finset_lem_111 (I : Finset aux_sym_247) : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs6217 I := aux_sym_1917.aux_lem_28911 le_rfl
private theorem of_finset_lem_345 (I : Finset aux_sym_247) : (aux_sym_1917.aux_sym_8411 ⊤ I).AuxNs6217 I := aux_sym_1917.aux_lem_19386 le_top

private theorem aux_sym_8892 (I J : Finset aux_sym_247) :
    (aux_sym_1917.F (aux_sym_3124 I)).add (aux_sym_1917.F (aux_sym_3124 J)) = aux_sym_1917.F (aux_sym_3124 (I ∪ J)) := by
  funext t
  simp only [aux_sym_1917.add, aux_sym_1917.F, eq_of_finset_lem_153]
  split_ifs <;> simp
private theorem eq_of_finset_lem_329 (I J : Finset aux_sym_247) : (aux_sym_1917.aux_sym_8411 ⊤ I).add (aux_sym_1917.aux_sym_8411 ⊤ J) = aux_sym_1917.aux_sym_8411 ⊤ (I ∪ J) := by
  funext t
  simp only [aux_sym_1917.add, aux_sym_1917.aux_sym_8411, eq_of_finset_lem_162, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem aux_eq_lem_4383 (hd : Disjoint I J) : aux_sym_9505 W (aux_sym_9859 (I ∪ J)) = aux_sym_9505 W (aux_sym_9859 I) ⊞₂ aux_sym_9505 W (aux_sym_9859 J) :=
  (congrArg W.F (aux_sym_8892 I J)).symm.trans (W.add I J _ _ (of_finset_lem_111 I) (of_finset_lem_111 J) hd)
theorem aux_eq_lem_14066 (hd : Disjoint I J) : finsetDef_215 W (I ∪ J) = finsetDef_215 W I ⊞₂ finsetDef_215 W J :=
  (congrArg W.F (eq_of_finset_lem_329 I J)).symm.trans (W.add I J _ _ (of_finset_lem_345 I) (of_finset_lem_345 J) hd)
theorem of_finset_lem_244 (I : Finset aux_sym_247) : aux_sym_6440.aux_sym_9799 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) := W.of_finset_lem_219 I
private theorem aux_lem_22966 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs6217 I) (hd : Disjoint I J) :
    aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.eq_zero_of_finset_lem_58 h (of_finset_lem_111 J) hd) (W.eq_zero_of_finset_lem_58 h (of_finset_lem_345 J) hd)).trans (add_zero 0)
theorem aux_eq_lem_14088 (hd : Disjoint I J) : finsetDef_215 W I = aux_sym_9505 W (aux_sym_9859 J) ⊞₂ finsetDef_215 W (I ∪ J) := by
  rw [aux_eq_lem_14066 hd, aux_sym_7494 (aux_sym_9505 W (aux_sym_9859 J))]
  exact (aux_sym_5591.aux_lem_114 ((aux_sym_7494 _ _).trans (of_finset_lem_244 J)) (aux_lem_22966 (of_finset_lem_345 I) hd).symm).symm
theorem aux_sym_155 (hd : Disjoint I J) : aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 (I ∪ J)) ⊞₂ finsetDef_215 W J := by
  rw [aux_eq_lem_4383 hd]
  exact (aux_sym_5591.aux_lem_114 (of_finset_lem_244 J) (aux_lem_22966 (of_finset_lem_111 I) hd)).symm

private theorem eq_zero_of_finset_lem_16 (I : Finset aux_sym_247) : (aux_sym_9505 W (aux_sym_9859 I)).aux_sym_181 = 0 := (W.aux_eq_zero_lem_665 ⟨I, of_finset_lem_111 I⟩).1

theorem aux_lem_10980 {S : W.M.Sub Unit} (h : S ∈ W.M.aux_sym_995 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit) :
    aux_sym_6440.AuxNs6352 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) S := by
  refine aux_sym_3844.aux_lem_3654 (of_finset_lem_244 I) (eq_zero_of_finset_lem_16 I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.of_finset_lem_40 on (aux_sym_1917.aux_lem_14245 (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [aux_sym_1917.aux_sym_627] at this
theorem aux_lem_19155 {S : W.M.Sub Unit} (h : AuxNs5562 W I S) : aux_sym_6440.AuxNs6352 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) S := by
  refine aux_sym_3844.aux_lem_3654 (of_finset_lem_244 I) (eq_zero_of_finset_lem_16 I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.of_finset_lem_40 aux_sym_1917.aux_lem_14245 on hd a
  rwa [aux_sym_1917.add_comm', aux_sym_1917.aux_sym_627] at this

theorem AuxNs6681.aux_sym_10934 [W.IsDense] {y : W.M.F} (h : AuxNs6681 I y) : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) y := by
  obtain ⟨α, h₀, h₁⟩ := AuxStruct53.IsDense.aux_sym_7269 (W := W)
  refine ((of_finset_lem_244 I).aux_sym_6701 y).2 ((aux_lem_2706 _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, aux_sym_3679, -, aux_sym_4681⟩ := dist_finset_le_lem_9 y (half_pos hε)
  obtain ⟨D, hd, aux_sym_5952⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have aux_sym_2786 := of_finset_lem_244 (W := W) (I ∪ D)
  have cc := aux_lem_3139 aux_sym_2786
  have hz : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 (I ∪ D))) (finsetDef_215 W (I ∪ D)) z := (aux_sym_2786.aux_sym_6701 z).1 fun t =>
    aux_lem_10980 (aux_sym_3844.aux_lem_29683 (subset_of_finset_lem_5 aux_sym_5952) (aux_sym_3844.aux_mem_lem_2453 (aux_sym_4681 t)))
  have top : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 D)) (finsetDef_215 W D) (aux_sym_9505 W (aux_sym_9859 (I ∪ D))) := by
    have := W.of_finset_lem_40 (of_finset_lem_111 D) (of_finset_lem_111 I) hd.symm
    rwa [aux_sym_8892, Finset.union_comm] at this
  have neg : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 D)) (finsetDef_215 W D) (finsetDef_215 W (I ∪ D)) := by
    have := W.of_finset_lem_40 (of_finset_lem_345 D) (of_finset_lem_345 I) hd.symm
    rwa [eq_of_finset_lem_329, Finset.union_comm] at this
  have aux_sym_4773 := aux_sym_3844.aux_lem_17418 h₀ h₁ (of_finset_lem_244 D) (eq_zero_of_finset_lem_16 D) aux_sym_2786 top neg fun t => aux_lem_19155 (h.aux_sym_90 hd.symm t)
  rw [(of_finset_lem_244 D).aux_sym_6701] at top neg aux_sym_4773
  refine ⟨proj _ y, ?_, ((dist_le_lem_261 cc y hz).trans aux_sym_3679).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, aux_sym_155 hd, aux_eq_lem_14088 hd, aux_sym_7494 (aux_sym_9505 W (aux_sym_9859 D))]
  exact (aux_lem_24100 ((aux_sym_7494 _ _).trans (of_finset_lem_244 D)) aux_sym_2786 (aux_sym_5591.symm top) (aux_sym_5591.symm neg)).2 _ (aux_sym_5591.symm aux_sym_4773)
    (aux_sym_5184 cc y)
end AuxNs5963

namespace aux_sym_788
theorem Is.top {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) : B.top W = aux_sym_9505 W Z := by rw [aux_sym_788.top, ← h]; rfl
theorem aux_sym_155 (B : aux_sym_788) : B.top W = B.g • aux_sym_9505 W (aux_sym_9859 B.I) := by
  rw [aux_sym_9505, eq_of_finset_lem_348, aux_eq_lem_8788 B.g ⟨_, of_finset_lem_111 B.I⟩, aux_sym_1917.aux_eq_lem_14042]
  rfl
theorem aux_sym_2786 (B : aux_sym_788) : aux_sym_6440.aux_sym_9799 (B.top W) (B.aux_sym_191 W) := by
  rw [aux_sym_155]
  exact aux_lem_5979 B.g (of_finset_lem_244 B.I)
theorem aux_eq_lem_10598 (g : auxDef_4947) (B : aux_sym_788) : (B.move g).top W = g • B.top W ∧ (B.move g).aux_sym_191 W = g • B.aux_sym_191 W := by
  rw [aux_sym_155, aux_sym_155]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem aux_lem_76 (B : aux_sym_788) :
    B.aux_sym_191 W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.aux_sym_5928 else ⊤ := by
  rw [aux_sym_788.aux_sym_191, finsetDef_215, aux_eq_lem_8788 B.g ⟨_, of_finset_lem_345 B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [aux_sym_1917.move, aux_sym_1917.aux_sym_8411, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem aux_eq_lem_13221 {B B' : aux_sym_788} (h : B.aux_sym_5928 = B'.aux_sym_5928) : B.aux_sym_191 W = B'.aux_sym_191 W := by rw [aux_lem_76, aux_lem_76, h]
private theorem aux_sym_10349.congr {B B' : aux_sym_788} (h : B.aux_sym_353 = B'.aux_sym_353) (h' : B.aux_sym_5928 = B'.aux_sym_5928) {y : W.M.F} (hy : B.aux_sym_10349 W y) :
    B'.aux_sym_10349 W y := by
  have back : ∀ {Y Y' : aux_sym_384 aux_sym_247}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, aux_sym_384.move_mul, e, ← aux_sym_384.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := AuxNs1285.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem aux_iff_lem_1377 {B B' : aux_sym_788} (h : B.aux_sym_353 = B'.aux_sym_353) (h' : B.aux_sym_5928 = B'.aux_sym_5928) (y : W.M.F) :
    B.aux_sym_10349 W y ↔ B'.aux_sym_10349 W y := ⟨aux_sym_10349.congr h h', aux_sym_10349.congr h.symm h'.symm⟩
theorem aux_lem_7423 (B : aux_sym_788) : B.aux_sym_7508 (B.top W) ∧ B.aux_sym_7508 (B.aux_sym_191 W) := by
  rw [aux_sym_788.aux_sym_7508, aux_sym_788.aux_sym_7508, aux_sym_155, aux_sym_788.aux_sym_191, inv_smul_smul, inv_smul_smul]
  exact ⟨of_finset_lem_247 (of_finset_lem_111 B.I), of_finset_lem_247 (of_finset_lem_345 B.I)⟩
private theorem aux_le_lem_10705 {g : auxDef_4947} {Y : aux_sym_384 aux_sym_247} {Z : aux_sym_1797 → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (aux_decl_574 g⁻¹ Z) := by
  rw [← aux_sym_384.aux_iff_lem_1183 g.1, aux_eq_lem_11065, ← aux_sym_384.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem AuxStruct11.symm {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) : B.AuxStruct11 B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem AuxStruct11.aux_sym_1207 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.aux_sym_191 W = B₁.aux_sym_191 W ⊞₂ B₂.aux_sym_191 W ∧ B₁.aux_sym_191 W = B₂.top W ⊞₂ B.aux_sym_191 W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : aux_sym_788} {I}, B.aux_sym_353 = (aux_sym_788.mk g I).aux_sym_353 → B.top W = g • aux_sym_9505 W (aux_sym_9859 I) := fun {B I} e => by
    rw [← aux_sym_155 ⟨g, I⟩, aux_sym_788.top, aux_sym_788.top, e]
  have neg : ∀ {B : aux_sym_788} {I}, B.aux_sym_5928 = (aux_sym_788.mk g I).aux_sym_5928 → B.aux_sym_191 W = g • finsetDef_215 W I := aux_eq_lem_13221
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← aux_sym_5795, ← aux_sym_5795, ← aux_sym_5795, ← aux_eq_lem_4383 hd, ← aux_eq_lem_14088 hd,
    ← aux_eq_lem_14066 hd]
  exact ⟨rfl, rfl, rfl⟩
theorem AuxStruct11.on {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B₁.aux_sym_7508 y) : B.aux_sym_7508 y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (aux_iff_lem_860 v c y).2 (AuxNs6681.mono ((aux_iff_lem_860 v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem AuxStruct11.aux_sym_90 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B.aux_sym_10349 W y) : B₁.aux_sym_10349 W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (aux_iff_lem_1377 v₁ c₁ y).2 (AuxNs1285.mono ((aux_iff_lem_1377 v c y).1 hy) Finset.subset_union_left)
theorem aux_lem_32861 (B : aux_sym_788) : AuxNs5943 {y | B.aux_sym_10349 W y} ∧ IsClosed {y | B.aux_sym_10349 W y} := by
  obtain ⟨cone, closed⟩ := of_finset_lem_292 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, aux_sym_788.aux_sym_10349, aux_sym_9332]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, aux_sym_788.aux_sym_10349, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, aux_sym_788.aux_sym_10349, aux_sym_5795]
    exact cone.box _ hx _ hy
private theorem aux_lem_4035 {B : aux_sym_788} {y : W.M.F}
    (h : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 B.I)) (finsetDef_215 W B.I) (B.g⁻¹ • y)) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y := by
  have := aux_lem_9745 B.g h
  rwa [smul_inv_smul, ← aux_sym_155] at this
theorem aux_lem_1993 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_10349 W y) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y :=
  aux_lem_4035 fun t => aux_lem_19155 (h t)
end aux_sym_788

variable [W.IsDense]
theorem aux_sym_788.AuxStruct11.aux_lem_11668 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B₂.aux_sym_7508 y) : B₁.aux_sym_10349 W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (aux_sym_788.aux_iff_lem_1377 v₁ c₁ y).2 (AuxNs6681.aux_sym_90 ((aux_sym_788.aux_iff_lem_860 v₂ c₂ y).1 hy) hd)
theorem aux_sym_34.aux_sym_90 {Z : aux_sym_1797 → Γ} {y : W.M.F} (h : aux_sym_34 Z y) {B : aux_sym_788} (aux_sym_5944 : B.auxDef_7216 Z) : B.aux_sym_10349 W y := by
  obtain ⟨A, hA⟩ := (aux_sym_5944.1.aux_decl_574 B.g⁻¹).aux_lem_3492
  have on : aux_sym_384.aux_sym_7508 (Setoid.ker (aux_decl_574 B.g⁻¹ Z)) (A \ B.I) :=
    (eq_of_finset_lem_90 A B.I).le.trans (sup_le hA (aux_sym_788.aux_le_lem_10705 aux_sym_5944.2))
  exact ((h.smul B.g⁻¹).aux_sym_7447 (iff_of_finset_lem_54.2 on)).aux_sym_90 Finset.disjoint_sdiff
theorem aux_sym_788.aux_lem_21342 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_7508 y) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y :=
  aux_sym_788.aux_lem_4035 (AuxNs6681.aux_sym_10934 h)
theorem aux_sym_788.aux_eq_lem_5648 {B : aux_sym_788} {x y : W.M.F} (hx : B.aux_sym_7508 x) (hy : B.aux_sym_7508 y) :
    aux_sym_6129 (B.top W) (x ⊞₂ y) = aux_sym_6129 (B.top W) x + aux_sym_6129 (B.top W) y :=
  aux_sym_5591.aux_eq_lem_12972 B.aux_sym_2786 ((B.aux_sym_2786.aux_sym_6701 x).1 (aux_sym_788.aux_lem_21342 hx)) ((B.aux_sym_2786.aux_sym_6701 y).1 (aux_sym_788.aux_lem_21342 hy))
theorem aux_eq_lem_5648 [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {x y : W.M.F} (hx : aux_sym_34 E x) (hy : aux_sym_34 E y) :
    aux_sym_6129 (aux_sym_9505 W E) (x ⊞₂ y) = aux_sym_6129 (aux_sym_9505 W E) x + aux_sym_6129 (aux_sym_9505 W E) y := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  rw [← hB.top]
  exact aux_sym_788.aux_eq_lem_5648 (hx.on hB.ge) (hy.on hB.ge)

end aux_sym_4249.aux_sym_1256
