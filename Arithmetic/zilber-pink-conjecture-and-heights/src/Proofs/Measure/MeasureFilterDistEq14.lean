module

public import Proofs.Measure.MeasureFilterDistExists3

public import Proofs.Measure.MeasureFilterDist24

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ : Type}

section AuxNs5963

variable {I J : Finset aux_sym_247}

private theorem eq_of_finset_lem_333 (I : Finset aux_sym_247) : aux_sym_9505 W (aux_sym_9859 I) = W.F (aux_sym_1917.F (aux_sym_3124 I)) := by
  rw [aux_sym_9505, eq_of_finset_lem_348]

private theorem of_finset_lem_196 {I D : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I)
    (h : Disjoint I D) : aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 D)) (finsetDef_215 W D) (W.F x) := by
  rw [eq_of_finset_lem_333]
  show aux_sym_6129 (W.F x) (W.F (aux_sym_1917.F (aux_sym_3124 D))) + aux_sym_6129 (W.F x) (W.F (aux_sym_1917.aux_sym_8411 ⊤ D)) = 0
  rw [W.eq_zero_of_finset_lem_58 hx (aux_sym_1917.aux_lem_28911 le_rfl) h, W.eq_zero_of_finset_lem_58 hx (aux_sym_1917.aux_lem_19386 le_top) h, add_zero]

private theorem aux_lem_2025 {I D : Finset aux_sym_247} (h : Disjoint I D) :
    aux_sym_5591 (aux_sym_9505 W (aux_sym_9859 D)) (finsetDef_215 W D) (aux_sym_9505 W (aux_sym_9859 I)) :=
  eq_of_finset_lem_333 (W := W) I ▸ of_finset_lem_196 (aux_sym_1917.aux_lem_28911 le_rfl) h

theorem aux_eq_lem_4383 (hd : Disjoint I J) : aux_sym_9505 W (aux_sym_9859 (I ∪ J)) = aux_sym_9505 W (aux_sym_9859 I) ⊞₂ aux_sym_9505 W (aux_sym_9859 J) := by
  rw [← (aux_sym_9780 (of_finset_lem_76 (aux_sym_1069.of_finset_lem_354 I)
    (aux_sym_1069.of_finset_lem_354 J) hd)).1, aux_sym_9505, aux_sym_9505, aux_eq_lem_16368, eq_of_finset_lem_348, eq_of_finset_lem_348, eq_of_finset_lem_348, eq_of_finset_lem_153]

theorem aux_eq_lem_14066 (hd : Disjoint I J) : finsetDef_215 W (I ∪ J) = finsetDef_215 W I ⊞₂ finsetDef_215 W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (aux_sym_1917.aux_lem_19386 le_top) (aux_sym_1917.aux_lem_19386 le_top) hd
  simp only [aux_sym_1917.aux_sym_8411, aux_sym_1917.add, eq_of_finset_lem_162]; split_ifs <;> first | rfl | simp

theorem of_finset_lem_244 (I : Finset aux_sym_247) : aux_sym_6440.aux_sym_9799 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) :=
  eq_of_finset_lem_333 (W := W) I ▸ W.of_finset_lem_219 I

theorem aux_eq_lem_14088 (hd : Disjoint I J) : finsetDef_215 W I = aux_sym_9505 W (aux_sym_9859 J) ⊞₂ finsetDef_215 W (I ∪ J) := by
  rw [aux_eq_lem_14066 hd, aux_sym_7494]
  exact (aux_sym_5591.aux_lem_114 ((aux_sym_7494 _ _).trans (of_finset_lem_244 J))
    (of_finset_lem_196 (aux_sym_1917.aux_lem_19386 le_top) hd).symm).symm

theorem aux_sym_155 (hd : Disjoint I J) : aux_sym_9505 W (aux_sym_9859 I) = aux_sym_9505 W (aux_sym_9859 (I ∪ J)) ⊞₂ finsetDef_215 W J := by
  rw [aux_eq_lem_4383 hd]; exact (aux_sym_5591.aux_lem_114 (of_finset_lem_244 J) (aux_lem_2025 hd)).symm

theorem aux_lem_10980 {S : W.M.Sub Unit} (h : S ∈ W.M.aux_sym_995 (finsetDef_67 aux_sym_1917.AuxNs392 W.F I) Unit) :
    aux_sym_6440.AuxNs6352 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) S := by
  rw [eq_of_finset_lem_333]
  refine aux_sym_3844.aux_lem_3654 (W.of_finset_lem_219 I) (W.aux_eq_zero_lem_665 ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [aux_sym_1917.aux_sym_627] using
    W.of_finset_lem_40 hx (aux_sym_1917.aux_lem_14245 (I := ∅)) (Finset.disjoint_empty_right I) a

theorem aux_lem_19155 {S : W.M.Sub Unit} (h : AuxNs5562 W I S) :
    aux_sym_6440.AuxNs6352 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) S := by
  rw [eq_of_finset_lem_333]
  refine aux_sym_3844.aux_lem_3654 (W.of_finset_lem_219 I) (W.aux_eq_zero_lem_665 ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [aux_sym_1917.add_comm', aux_sym_1917.aux_sym_627] using W.of_finset_lem_40 (aux_sym_1917.aux_lem_14245 (I := I)) hx hd a

theorem AuxNs6681.aux_sym_10934 [W.IsDense] {y : W.M.F} (h : AuxNs6681 I y) :
    aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) y := by
  obtain ⟨α, α₀, α₁⟩ := AuxStruct53.IsDense.aux_sym_7269 W
  rw [(of_finset_lem_244 I).aux_iff_lem_232]
  refine (aux_lem_2706 _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, aux_sym_4681⟩ := dist_finset_le_lem_9 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have h_step_36445 := of_finset_lem_244 (W := W) (J \ I)
  have h_step_32028 : aux_sym_6440.aux_sym_9799 (finsetDef_215 W (J \ I)) (aux_sym_9505 W (aux_sym_9859 (J \ I))) := (aux_sym_7494 _ _).trans h_step_36445
  have h_step_18901 := of_finset_lem_244 (W := W) (I ∪ J \ I)
  have pm := aux_eq_lem_4383 (W := W) hID ▸ aux_sym_5591.box h_step_36445 (aux_lem_2025 hID) (aux_lem_7677 h_step_36445)
  have pm' := aux_eq_lem_14066 (W := W) hID ▸
    aux_sym_5591.box h_step_36445 (of_finset_lem_196 (aux_sym_1917.aux_lem_19386 le_top) hID) (aux_lem_7677 h_step_32028).symm
  have h_step_7105 := aux_sym_3844.aux_lem_17418 α₀ α₁ h_step_36445
    (eq_of_finset_lem_333 (W := W) _ ▸ (W.aux_eq_zero_lem_665 ⟨_, aux_sym_1917.aux_lem_28911 le_rfl⟩).1) h_step_18901
    (h_step_36445.aux_iff_lem_232.2 pm) (h_step_36445.aux_iff_lem_232.2 pm') (aux_lem_19155 <| AuxNs6681.aux_sym_90 h hID.symm ·)
  have aux_sym_6407 := aux_sym_10020.aux_lem_24100 h_step_32028 h_step_18901 pm.symm pm'.symm
  have aux_sym_10934 := (show aux_sym_6440.aux_sym_9799 _ _ from aux_sym_6407.1).aux_iff_lem_232.2
    (aux_sym_6407.2 _ (h_step_36445.aux_iff_lem_232.1 h_step_7105).symm (AuxNs355.aux_sym_5184 (aux_lem_3139 h_step_18901) y))
  rw [← aux_sym_155 hID, aux_sym_7494, ← aux_eq_lem_14088 hID] at aux_sym_10934
  refine ⟨_, (of_finset_lem_244 I).aux_iff_lem_232.1 aux_sym_10934, (AuxNs355.dist_le_lem_261 (aux_lem_3139 h_step_18901) y
    (h_step_18901.aux_iff_lem_232.1 fun t => aux_lem_10980 (aux_sym_3844.aux_lem_29683 (subset_of_finset_lem_5 ?_)
      (aux_sym_3844.aux_mem_lem_2453 (aux_sym_4681 t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end AuxNs5963

namespace aux_sym_788

private theorem aux_eq_lem_4169 (g : auxDef_4947) : (⊥ : aux_sym_384 aux_sym_247).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [aux_sym_384.move]; simp

private theorem aux_eq_lem_1138 (g : auxDef_4947) : (⊤ : aux_sym_384 aux_sym_247).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [aux_sym_384.move]

theorem Is.top {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) : B.top W = aux_sym_9505 W Z := by
  simp only [aux_sym_788.top, aux_sym_9505, show Setoid.ker Z = B.aux_sym_353 from h]

theorem aux_sym_155 (B : aux_sym_788) : B.top W = B.g • aux_sym_9505 W (aux_sym_9859 B.I) := by
  rw [aux_sym_7913 B.g (aux_sym_1069.of_finset_lem_390 B.I)]
  simp only [aux_sym_788.top, aux_sym_9505, aux_eq_lem_11065, eq_of_finset_lem_348, aux_sym_788.aux_sym_353]

theorem aux_sym_2786 (B : aux_sym_788) : aux_sym_6440.aux_sym_9799 (B.top W) (B.aux_sym_191 W) :=
  (aux_sym_788.aux_sym_155 (W := W) B) ▸ aux_lem_5979 B.g (of_finset_lem_244 B.I)

theorem aux_eq_lem_10598 (g : auxDef_4947) (B : aux_sym_788) :
    (B.move g).top W = g • B.top W ∧ (B.move g).aux_sym_191 W = g • B.aux_sym_191 W := by
  simp [aux_sym_788.aux_sym_155, aux_sym_788.aux_sym_191, aux_sym_788.move, mul_smul]

theorem aux_eq_lem_13221 {B B' : aux_sym_788} (h : B.aux_sym_5928 = B'.aux_sym_5928) : B.aux_sym_191 W = B'.aux_sym_191 W := by
  simp only [aux_sym_788.aux_sym_191, finsetDef_215]; repeat rw [aux_eq_lem_8788 _ ⟨_, aux_sym_1917.aux_lem_19386 le_top⟩]
  congr 1; funext t; simp only [aux_sym_1917.move, aux_sym_1917.aux_sym_8411, top_inf_eq]
  split_ifs <;> first | exact h | rw [aux_eq_lem_4169, aux_eq_lem_4169] | rw [aux_eq_lem_1138, aux_eq_lem_1138]

theorem aux_iff_lem_1377 {B B' : aux_sym_788} (h : B.aux_sym_353 = B'.aux_sym_353) (h' : B.aux_sym_5928 = B'.aux_sym_5928) (y : W.M.F) :
    B.aux_sym_10349 W y ↔ B'.aux_sym_10349 W y := by
  suffices ∀ {B B' : aux_sym_788}, B.aux_sym_353 = B'.aux_sym_353 → B.aux_sym_5928 = B'.aux_sym_5928 → aux_sym_788.aux_sym_10349 W B y → aux_sym_788.aux_sym_10349 W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' aux_sym_6589 hc hy
  have back {V U} (e : aux_sym_384.move B.g.1 V = aux_sym_384.move B'.g.1 U) : aux_sym_384.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (aux_sym_384.move (B'.g⁻¹).1) e).trans (congrArg (aux_sym_384.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [aux_sym_788.aux_sym_10349, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    AuxNs1285.move (back aux_sym_6589) (back hc) hy

theorem aux_lem_7423 (B : aux_sym_788) : B.aux_sym_7508 (B.top W) ∧ B.aux_sym_7508 (B.aux_sym_191 W) := by
  simp only [aux_sym_788.aux_sym_7508, aux_sym_788.aux_sym_155, aux_sym_788.aux_sym_191, inv_smul_smul, aux_sym_9505, eq_of_finset_lem_348, finsetDef_215]
  exact ⟨of_finset_lem_247 (aux_sym_1917.aux_lem_28911 le_rfl), of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top)⟩

theorem AuxStruct11.symm {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) : B.AuxStruct11 B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem AuxStruct11.aux_sym_1207 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.aux_sym_191 W = B₁.aux_sym_191 W ⊞₂ B₂.aux_sym_191 W ∧ B₁.aux_sym_191 W = B₂.top W ⊞₂ B.aux_sym_191 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : aux_sym_788} {I : Finset aux_sym_247} (aux_sym_6589 : C.aux_sym_353 = ({ g := g, I := I } : aux_sym_788).aux_sym_353) :
      C.top W = g • aux_sym_9505 W (aux_sym_9859 I) := by simp only [aux_sym_788.top, aux_sym_6589]; exact aux_sym_788.aux_sym_155 _
  have neg {C : aux_sym_788} {I : Finset aux_sym_247} (hc : C.aux_sym_5928 = ({ g := g, I := I } : aux_sym_788).aux_sym_5928) :
      C.aux_sym_191 W = g • finsetDef_215 W I := aux_sym_788.aux_eq_lem_13221 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, aux_sym_1256.aux_eq_lem_4383 hd, aux_sym_5795]
  · rw [neg h', neg h₁', neg h₂', aux_sym_1256.aux_eq_lem_14066 hd, aux_sym_5795]
  · rw [neg h₁', top h₂, neg h', aux_sym_1256.aux_eq_lem_14088 hd, aux_sym_5795]

theorem AuxStruct11.on {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B₁.aux_sym_7508 y) : B.aux_sym_7508 y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (aux_iff_lem_860 h h' y).2 fun k I' hr hdis =>
    (aux_iff_lem_860 h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem AuxStruct11.aux_sym_90 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B.aux_sym_10349 W y) :
    B₁.aux_sym_10349 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (aux_sym_788.aux_iff_lem_1377 h₁ h₁' y).2
    (AuxNs1285.mono ((aux_sym_788.aux_iff_lem_1377 h h' y).1 hy) Finset.subset_union_left)

theorem aux_lem_32861 (B : aux_sym_788) : AuxNs5943 {y | B.aux_sym_10349 W y} ∧ IsClosed {y | B.aux_sym_10349 W y} := by
  obtain ⟨cone, closed⟩ := of_finset_lem_292 (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (aux_sym_9332 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (nnreal_eq_lem_4 W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (aux_sym_5795 B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem aux_lem_32609 {B : aux_sym_788} {y : W.M.F}
    (h : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 B.I)) (finsetDef_215 W B.I) (B.g⁻¹ • y)) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y := by
  have aux_sym_864 := aux_lem_9745 B.g h
  rwa [smul_inv_smul, ← aux_sym_788.aux_sym_155] at aux_sym_864

theorem aux_lem_1993 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_10349 W y) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y :=
  aux_lem_32609 fun a => aux_lem_19155 (h a)

end aux_sym_788

variable [W.IsDense]

theorem aux_sym_788.AuxStruct11.aux_lem_11668 {B B₁ B₂ : aux_sym_788} (h : B.AuxStruct11 B₁ B₂) {y : W.M.F} (hy : B₂.aux_sym_7508 y) :
    B₁.aux_sym_10349 W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (aux_sym_788.aux_iff_lem_1377 h₁ h₁' y).2 (AuxNs6681.aux_sym_90 ((aux_sym_788.aux_iff_lem_860 h₂ h₂' y).1 hy) hd)

theorem aux_sym_34.aux_sym_90 {Z : aux_sym_1797 → Γ} {y : W.M.F} (h : aux_sym_34 Z y) {B : aux_sym_788} (aux_sym_5944 : B.auxDef_7216 Z) : B.aux_sym_10349 W y := by
  obtain ⟨⟨J, aux_sym_5952⟩, hle⟩ := aux_sym_1069.aux_eq_lem_16123 B ▸ aux_sym_1069.aux_lem_32473 aux_sym_5944 B.g⁻¹
  have dep : DependsOn (aux_decl_574 B.g⁻¹ Z) ((J \ B.I : Finset aux_sym_247) : Set aux_sym_247) :=
    iff_of_finset_lem_54.2 (show aux_sym_3124 (J \ B.I) ≤ _ from
      eq_of_finset_lem_90 J B.I ▸ sup_le (iff_of_finset_lem_54.1 aux_sym_5952) hle)
  exact AuxNs6681.aux_sym_90 (fun k I' hr hdis =>
    aux_sym_34.smul h B.g⁻¹ k (Renaming.eq_of_finset_lem_117 hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem aux_sym_788.aux_lem_21342 {B : aux_sym_788} {y : W.M.F} (h : B.aux_sym_7508 y) : aux_sym_6440.AuxNs5301 (B.top W) (B.aux_sym_191 W) y :=
  aux_sym_788.aux_lem_32609 (AuxNs6681.aux_sym_10934 h)

theorem aux_sym_788.aux_eq_lem_5648 {B : aux_sym_788} {x y : W.M.F} (hx : B.aux_sym_7508 x) (hy : B.aux_sym_7508 y) :
    aux_sym_6129 (B.top W) (x ⊞₂ y) = aux_sym_6129 (B.top W) x + aux_sym_6129 (B.top W) y :=
  aux_sym_6440.aux_sym_9799.aux_eq_lem_12972 (aux_sym_788.aux_sym_2786 B) (aux_sym_788.aux_lem_21342 hx) (aux_sym_788.aux_lem_21342 hy)

theorem aux_eq_lem_5648 [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {x y : W.M.F} (hx : aux_sym_34 E x)
    (hy : aux_sym_34 E y) :
    aux_sym_6129 (aux_sym_9505 W E) (x ⊞₂ y) = aux_sym_6129 (aux_sym_9505 W E) x + aux_sym_6129 (aux_sym_9505 W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hE <| of_finset_lem_76
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← aux_sym_788.Is.top hB]
  exact aux_sym_788.aux_eq_lem_5648 (aux_sym_34.on hx hB.ge) (aux_sym_34.on hy hB.ge)

end aux_sym_4249.aux_sym_1256
