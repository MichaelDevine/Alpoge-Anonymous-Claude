module

public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem aux_lem_29502 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    AuxNs2909 (f ∘ E) :=
  h.comp (aux_lem_18682 (Equiv.ofBijective f hf))
theorem aux_lem_24822 (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (f ∘ Z) Z :=
  aux_sym_1069.aux_lem_24822 Z f
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') :=
  aux_sym_1069.aux_sym_10186 Z Z'
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') :=
  aux_sym_1069.aux_sym_2975 Z Z'
theorem aux_lem_2619 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [aux_sym_788.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem aux_lem_2336 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : B.Is Z) (h' : auxDef_10189 Z' Z) :
    B.auxDef_12924 Z' := by
  rw [aux_sym_788.auxDef_12924, ← h]
  exact aux_le_lem_491 h'
theorem aux_lem_19688 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) {y : W.M.F} (hy : aux_sym_34 Z y) : B.aux_sym_7508 y :=
  hy.on h.ge
structure AuxStruct27 [Fintype Γ] (I : Finset aux_sym_247) (e : aux_sym_1797 → Γ) : Prop where
  aux_sym_4795 : AuxNs2909 e
  is : (aux_sym_788.aux_decl_51 I).Is e

namespace AuxStruct27
variable [Fintype Γ] [Fintype Δ] {I J : Finset aux_sym_247} {e : aux_sym_1797 → Γ} {w : aux_sym_1797 → Δ}
theorem aux_sym_242 (h : AuxStruct27 I e) : DependsOn e (I : Set aux_sym_247) :=
  aux_sym_1069.aux_sym_10659 h.is
theorem aux_lem_150 (h : AuxStruct27 I e) (h' : AuxStruct27 J w) (hd : Disjoint I J) : Indep e w :=
  of_finset_lem_76 h.aux_sym_242 h'.aux_sym_242 hd
theorem aux_sym_352 (h : AuxStruct27 I e) (h' : AuxStruct27 J w) (hd : Disjoint I J) : AuxStruct27 (I ∪ J) (aux_sym_352 e w) :=
  ⟨aux_sym_3104.2 ⟨h.aux_sym_4795, h'.aux_sym_4795, h.aux_lem_150 h' hd⟩, by
    rw [aux_sym_1069.iff_of_finset_lem_31, aux_eq_lem_16368, aux_sym_1069.iff_of_finset_lem_31.1 h.is,
      aux_sym_1069.iff_of_finset_lem_31.1 h'.is, eq_of_finset_lem_153]⟩
theorem aux_lem_472 (h : AuxStruct27 I e) {f : Γ → Δ} (hf : Function.Bijective f) : AuxStruct27 I (f ∘ e) :=
  ⟨aux_lem_29502 h.aux_sym_4795 hf, aux_lem_2619 h.is hf.injective⟩
theorem aux_sym_7447 (h : AuxStruct27 I e) {y : W.M.F} (hy : aux_sym_34 e y) : AuxNs6681 I y :=
  hy.aux_sym_7447 h.aux_sym_242
theorem aux_eq_lem_14088 (h' : AuxStruct27 J w) (hd : Disjoint I J) : finsetDef_215 W I = aux_sym_9505 W w ⊞₂ finsetDef_215 W (I ∪ J) := by
  rw [aux_sym_4249.aux_sym_1256.aux_eq_lem_14088 hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [aux_sym_1069.iff_of_finset_lem_31.1 h'.is]
  rfl
end AuxStruct27

private theorem of_finset_lem_199 {S : Finset aux_sym_247} {z : aux_sym_1797 → Γ} (hz : (aux_sym_788.aux_decl_51 S).Is z) {g : auxDef_4947}
    (hg : aux_decl_574 g z = z) : (aux_sym_788.mk g S).Is z := by
  show Setoid.ker z = aux_sym_384.move g.1 (aux_sym_3124 S)
  rw [← aux_sym_1069.iff_of_finset_lem_31.1 hz, ← aux_eq_lem_11065, hg]

private theorem eq_of_finset_lem_133 [Fintype Δ] {S₁ S₂ S : Finset aux_sym_247} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : auxDef_4947} (hg : Renaming g.1 S) {z : aux_sym_1797 → Δ} (hz : AuxStruct27 S₂ z) :
    (aux_sym_788.mk g S₁).aux_sym_191 W = aux_sym_9505 W (aux_decl_574 g z) ⊞₂ finsetDef_215 W S := by
  have hn : g • finsetDef_215 W S = finsetDef_215 W S :=
    (aux_sym_788.aux_eq_lem_13221 (B := ⟨g, S⟩) (B' := aux_sym_788.aux_decl_51 S) hg.eq_of_finset_lem_403.2).trans (one_smul _ _)
  show g • finsetDef_215 W S₁ = _
  rw [hz.aux_eq_lem_14088 hd, hS, aux_sym_5795, aux_sym_7913 g hz.aux_sym_4795.1, hn]

private theorem aux_sym_7565 [Fintype Δ] {S : Finset aux_sym_247} {Z : aux_sym_1797 → Δ} (h : AuxStruct27 S Z) (F : Δ ≃ Δ) :
    ∃ g : auxDef_4947, Renaming g.1 S ∧ aux_decl_574 g Z = F ∘ Z :=
  aux_sym_1256.conj h.aux_sym_242 (aux_sym_1069.aux_lem_12682 h.aux_sym_242 (aux_sym_1069.aux_lem_24822 Z F))
    (aux_sym_1069.aux_lem_22646 h.aux_sym_4795 (h.aux_sym_4795.comp (aux_lem_18682 F)))

variable [W.IsDense]

theorem aux_eq_lem_15907 {B : aux_sym_788} {z : aux_sym_1797 → Γ} {z' : aux_sym_1797 → Δ} (h : Indep z z') (hz : B.auxDef_12924 z)
    (hz' : B.auxDef_12924 z') :
    aux_sym_9505 W z ⊞₂ (aux_sym_9505 W z' ⊞₂ B.aux_sym_191 W) = aux_sym_9505 W (aux_sym_352 z z') ⊞₂ B.aux_sym_191 W := by
  rw [(aux_sym_9780 h).1, aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_eq_zero_lem_9 B) (aux_lem_2025 ((aux_sym_9660 h.1).on hz)).symm
    (aux_lem_2025 ((aux_sym_9660 h.2.1).on hz')).symm]
theorem eq_of_nnreal_lem_64 {B : aux_sym_788} {x y : W.M.F} (hx : B.aux_sym_7508 x) (hy : B.aux_sym_7508 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.aux_sym_191 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.aux_sym_191 W := by
  rw [aux_sym_7451]
  exact (aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_sym_10020.aux_lem_20007 (aux_eq_zero_lem_9 B) θ) ((aux_lem_2025 hx).symm.aux_lem_238 θ)
    (((aux_lem_2025 hy).symm.smul θ).aux_lem_238 θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure AuxNs2758 (θ : ℝ≥0) (M P : (aux_sym_1797 → Γ) → W.M.F) : Prop where
  aux_sym_9297 : AuxStruct273 M
  aux_sym_8061 : AuxStruct273 P
  sum : ∀ e, AuxNs2909 e → P e ⊞₂ M e = θ • aux_sym_9505 W e
  le : Le M fun e => θ • aux_sym_9505 W e
  neg : ∀ e, AuxNs2909 e → M (fun ω => -e ω) = M e

def finsetDef_306 (W : AuxStruct53 K) (I : Finset aux_sym_247) (e w : aux_sym_1797 → Γ) : W.M.F :=
  aux_sym_9505 W (fun ω => e ω + w ω) ⊞₂ finsetDef_215 W I

variable {θ : ℝ≥0} {M P : (aux_sym_1797 → Γ) → W.M.F} {I J J' : Finset aux_sym_247} {e w w' : aux_sym_1797 → Γ}

omit [W.IsDense] in
private theorem aux_lem_7516 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    AuxNs6681 (I ∪ J) (aux_sym_9505 W fun ω => e ω + w ω) :=
  have f := aux_sym_1069.aux_lem_24822 (aux_sym_352 e w) fun p : Γ × Γ => p.1 + p.2
  (he.aux_sym_352 hw hd).aux_sym_7447 ((aux_sym_9660 ((he.aux_sym_352 hw hd).aux_sym_4795.1.aux_decl_1006 f)).mono f)

private theorem aux_eq_lem_5481 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hw' : AuxStruct27 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (aux_sym_5952 : Disjoint J J') {g : auxDef_4947} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : aux_decl_574 g e = fun ω => e ω + w ω + w' ω) (h_step_25793 : aux_decl_574 g w' = w') :
    (aux_sym_788.mk g J).aux_sym_191 W = finsetDef_306 W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', aux_sym_5952⟩
  rw [eq_of_finset_lem_133 (Finset.disjoint_union_right.2 ⟨hd.symm, aux_sym_5952⟩) (by ext; simp; tauto) hg
    (he.aux_sym_352 hw' hd')]
  show aux_sym_9505 W (aux_sym_352 (aux_decl_574 g e) (aux_decl_574 g w')) ⊞₂ _ = _
  rw [ge, h_step_25793, finsetDef_306, AuxStruct27.aux_eq_lem_14088 hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_10851 (of_finset_lem_244 _))
      (aux_lem_2137 (of_finset_lem_244 _) ((aux_lem_7516 he hw hd).mono ?_).aux_sym_10934).symm
      (aux_lem_2137 (of_finset_lem_244 _) ((hw'.aux_sym_7447 (aux_sym_9660 hw'.aux_sym_4795.1)).mono ?_).aux_sym_10934).symm,
    ← (aux_sym_9780 (((he.aux_sym_352 hw hd).aux_lem_150 hw' h₂).mono
      (aux_sym_1069.aux_lem_24822 _ fun p : Γ × Γ => p.1 + p.2) (aux_sym_1069.aux_lem_22342 _))).1]
  · congr 1
    exact aux_eq_lem_12077 (aux_sym_1069.aux_lem_24822 (aux_sym_352 _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem aux_eq_lem_6012 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    ∃ B : aux_sym_788, B.Is e ∧ B.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := aux_sym_7565 (he.aux_sym_352 hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, of_finset_lem_199 he.is (congrArg (Prod.fst ∘ ·) h),
    (eq_of_finset_lem_133 hd rfl hg hw).trans
      (congrArg (aux_sym_9505 W · ⊞₂ finsetDef_215 W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem aux_eq_lem_493 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    (∃ B : aux_sym_788, B.Is e ∧ B.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w) ∧
      ∃ B : aux_sym_788, B.Is w ∧ B.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w := by
  refine ⟨aux_eq_lem_6012 he hw hd, ?_⟩
  simpa only [finsetDef_306, add_comm (w _), Finset.union_comm J I] using aux_eq_lem_6012 (W := W) hw he hd.symm
omit [W.IsDense] in
theorem aux_lem_12544 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    AuxNs6681 (I ∪ J) (finsetDef_306 W (I ∪ J) e w) :=
  (of_finset_lem_31 (I ∪ J)).1.box _ (aux_lem_7516 he hw hd) _ (of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top))
theorem AuxNs2758.swap (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • finsetDef_306 W (I ∪ J) e w = M w ⊞₂ θ • finsetDef_306 W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.aux_sym_352 hw hd).aux_sym_4795.comp
    (aux_lem_18682 (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.aux_sym_4795] at k
  unfold finsetDef_306
  rw [← eq_of_finset_lem_426, eq_of_nnreal_lem_64
    (iff_of_finset_lem_6.2 ((he.aux_sym_7447 (h.aux_sym_9297.eqv.aux_sym_35 he.aux_sym_4795)).mono Finset.subset_union_left))
    (iff_of_finset_lem_6.2 (aux_lem_7516 he hw hd)), eq_of_nnreal_lem_64
    (iff_of_finset_lem_6.2 ((hw.aux_sym_7447 (h.aux_sym_9297.eqv.aux_sym_35 hw.aux_sym_4795)).mono Finset.subset_union_right))
    (iff_of_finset_lem_6.2 (aux_lem_7516 he hw hd)), ← k]
theorem AuxNs2758.aux_sym_2786 (h : AuxNs2758 θ M P) (hw : AuxNs2909 w) {B : aux_sym_788} (hB : B.Is w) :
    (M w ⊞₂ θ • B.aux_sym_191 W) ⊞₂ P w = 0 ∧ AuxNs3846 (M w ⊞₂ θ • B.aux_sym_191 W) ∧ B.aux_sym_7508 (M w ⊞₂ θ • B.aux_sym_191 W) := by
  have aux_sym_9255 := aux_sym_10020.aux_lem_20007 (aux_eq_zero_lem_9 (W := W) B) θ
  have aux_sym_3510 := (h.aux_sym_9297.eqv.aux_sym_35 hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.aux_sym_191 W) ⊞₂ P w = 0 := by
    rw [aux_sym_7494 _ (P w), ← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_9255
      ((aux_lem_2025 ((h.aux_sym_8061.eqv.aux_sym_35 hw).on hB.ge)).symm.aux_lem_238 θ) ((aux_lem_2025 aux_sym_3510).symm.aux_lem_238 θ),
      h.sum w hw, ← hB.top (W := W), aux_sym_7494, aux_sym_9255]
  refine ⟨h₀, fun p hp => ?_,
    (aux_sym_6925 B).1.box _ aux_sym_3510 _ ((aux_sym_6925 B).1.smul θ _ (aux_sym_788.aux_lem_7423 B).2)⟩
  simpa [h₀, aux_sym_876 p, (h.aux_sym_8061.aux_sym_3123 w hw).aux_sym_6021 ((h.aux_sym_8061.eqv.aux_sym_35 hw).aux_sym_6757 hw.1) hp] using
    aux_lem_27896 p (M w ⊞₂ θ • B.aux_sym_191 W) (P w)
theorem AuxNs2758.aux_sym_8686 (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hw' : AuxStruct27 J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (aux_sym_5952 : Disjoint J J') :
    aux_sym_6129 (M e ⊞₂ θ • finsetDef_306 W (I ∪ J') e w') (M e ⊞₂ θ • finsetDef_306 W (I ∪ J) e w) = 0 ∧
      aux_sym_6129 (M e ⊞₂ θ • finsetDef_306 W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := aux_sym_7565 ((hw.aux_sym_352 hw' aux_sym_5952).aux_sym_352 he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : aux_decl_574 g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have aux_sym_10449 : aux_decl_574 g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have h_step_25793 : aux_decl_574 g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← aux_eq_lem_5481 he hw hw' hd hd' aux_sym_5952 hg ge h_step_25793,
    ← aux_eq_lem_5481 he hw' hw hd' hd aux_sym_5952.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) aux_sym_10449]
  have o := h.aux_sym_2786 hw.aux_sym_4795 (of_finset_lem_199 hw.is aux_sym_10449)
  have o' := h.aux_sym_2786 hw'.aux_sym_4795 (of_finset_lem_199 hw'.is h_step_25793)
  have sp := (of_finset_lem_311 g aux_sym_5952).symm
  exact ⟨aux_sym_9868 o'.2.1 o'.2.2 (sp.aux_lem_11668 o.2.2),
    aux_sym_9868 o'.2.1 o'.2.2 (sp.aux_lem_11668 ((h.aux_sym_8061.eqv.aux_sym_35 hw.aux_sym_4795).on (of_finset_lem_199 hw.is aux_sym_10449).ge))⟩
theorem AuxNs2758.aux_sym_2528 (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) {J : ℕ → Finset aux_sym_247} {w : ℕ → aux_sym_1797 → Γ}
    (hw : ∀ i, AuxStruct27 (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (aux_sym_5952 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : aux_sym_34 e ξ) (hip : θ * aux_sym_6129 ξ (aux_sym_9505 W e) ≤ aux_sym_6129 ξ (M e)) (n : ℕ) :
    aux_sym_2804 (aux_sym_2528 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) n) ^ 2 ≤
            aux_sym_2804 ξ ^ 2 + aux_sym_2804 (P e) ^ 2 / (n + 1) ∧
      dist (aux_sym_2528 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        aux_sym_2804 (P e) ^ 2 / (n + 1) := by
  have h_step_19063 : ∀ i, (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (aux_eq_lem_493 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.aux_sym_2786 (hw i).aux_sym_4795 hB).1
  have hP : ∀ i, aux_sym_6129 ξ (P (w i)) = 0 := fun i => (aux_sym_876 _ _).trans (aux_eq_zero_lem_338
    (he.aux_lem_150 (hw i) (hd i)).symm (h.aux_sym_8061.aux_sym_3123 _ (hw i).aux_sym_4795) (h.aux_sym_8061.eqv.aux_sym_35 (hw i).aux_sym_4795) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) ∧
        0 ≤ aux_sym_6129 ξ (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (aux_eq_lem_493 (W := W) he (hw i) (hd i)).1
    have aux_sym_9255 := aux_sym_10020.aux_lem_20007 (aux_eq_zero_lem_9 (W := W) B) θ
    have h_step_30722 := (aux_lem_2025 (hξ.on hB.ge)).symm.aux_lem_238 θ
    have pM := (aux_lem_2025 ((h.aux_sym_9297.eqv.aux_sym_35 he.aux_sym_4795).on hB.ge)).symm.aux_lem_238 θ
    have e₁ := h_step_30722.symm
    rw [aux_sym_10020.aux_sym_5591, eq_of_nnreal_lem_359, hB.top] at e₁
    rw [← hn, aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_9255 pM h_step_30722]
    exact ⟨aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_9255 h_step_30722 pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine dist_le_lem_291 (P := fun i => P (w i)) h_step_19063 (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' aux_sym_8036 => h.aux_sym_8686 he (hw i) (hw i') (hd i) (hd i') (aux_sym_5952 i i' (Ne.symm aux_sym_8036)))
    (fun i => ?_) n
  · have h₁ := aux_lem_27896 ξ (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) (P (w i))
    rw [h_step_19063 i, hP i, aux_eq_zero_lem_235] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.aux_sym_4795.1 (hw i).aux_sym_4795.1
      (aux_sym_1069.aux_lem_22646 he.aux_sym_4795 (hw i).aux_sym_4795)
    rw [← (aux_sym_10020.dist_eq_lem_16 (h_step_19063 i)).1, ← hg, ← h.aux_sym_8061.eqv g e he.aux_sym_4795, aux_sym_2804, aux_sym_2804,
      ← dist_smul g (P e) 0, aux_sym_9332]
end aux_sym_4249.aux_sym_1256.AuxNs2796
