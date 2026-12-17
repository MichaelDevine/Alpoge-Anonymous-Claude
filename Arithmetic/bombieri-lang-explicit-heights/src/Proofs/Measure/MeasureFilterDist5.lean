module

public import Proofs.Measure.MeasureFilterDistEq6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem aux_lem_29502 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ} (hf : Function.Bijective f) :
    AuxNs2909 (f ∘ E) := h.comp (aux_lem_18682 (Equiv.ofBijective f hf))
theorem aux_lem_24822 (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem aux_lem_2619 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [aux_sym_788.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem aux_lem_2336 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : B.Is Z) (h' : auxDef_10189 Z' Z) : B.auxDef_12924 Z' := by
  rw [aux_sym_788.auxDef_12924, ← h]
  exact fun a b e => h' a b e
theorem aux_lem_19688 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (h : B.Is Z) {y : W.M.F} (hy : aux_sym_34 Z y) : B.aux_sym_7508 y :=
  hy.on (aux_lem_2336 h fun _ _ e => e)

structure AuxStruct27 [Fintype Γ] (I : Finset aux_sym_247) (e : aux_sym_1797 → Γ) : Prop where
  aux_sym_4795 : AuxNs2909 e
  is : (aux_sym_788.aux_decl_51 I).Is e

namespace AuxStruct27
variable [Fintype Γ] [Fintype Δ] {I J : Finset aux_sym_247} {e : aux_sym_1797 → Γ} {w : aux_sym_1797 → Δ}
theorem aux_sym_242 (h : AuxStruct27 I e) : DependsOn e (I : Set aux_sym_247) := iff_of_finset_lem_54.2 h.is.ge
theorem aux_lem_150 (h : AuxStruct27 I e) (h' : AuxStruct27 J w) (hd : Disjoint I J) : Indep e w := of_finset_lem_76 h.aux_sym_242 h'.aux_sym_242 hd
theorem aux_sym_352 (h : AuxStruct27 I e) (h' : AuxStruct27 J w) (hd : Disjoint I J) : AuxStruct27 (I ∪ J) (aux_sym_352 e w) :=
  ⟨aux_sym_3104.2 ⟨h.aux_sym_4795, h'.aux_sym_4795, h.aux_lem_150 h' hd⟩, by
    rw [aux_sym_788.Is, aux_eq_lem_16368, h.is, h'.is]; exact (eq_of_finset_lem_153 I J).symm⟩
theorem aux_lem_472 (h : AuxStruct27 I e) {f : Γ → Δ} (hf : Function.Bijective f) : AuxStruct27 I (f ∘ e) :=
  ⟨aux_lem_29502 h.aux_sym_4795 hf, aux_lem_2619 h.is hf.1⟩
theorem aux_sym_7447 (h : AuxStruct27 I e) {y : W.M.F} (hy : aux_sym_34 e y) : AuxNs6681 I y := hy.aux_sym_7447 h.aux_sym_242
theorem aux_eq_lem_14088 (h' : AuxStruct27 J w) (hd : Disjoint I J) : finsetDef_215 W I = aux_sym_9505 W w ⊞₂ finsetDef_215 W (I ∪ J) := by
  have := (of_finset_lem_311 1 hd).aux_sym_1207 (W := W) |>.2.2
  rwa [← aux_sym_788.aux_decl_51, ← aux_sym_788.aux_decl_51, ← aux_sym_788.aux_decl_51, eq_of_finset_lem_426, eq_of_finset_lem_426, h'.is.top] at this
end AuxStruct27

variable [W.IsDense]
theorem aux_eq_lem_15907 {B : aux_sym_788} {z : aux_sym_1797 → Γ} {z' : aux_sym_1797 → Δ} (h : Indep z z') (hz : B.auxDef_12924 z) (hz' : B.auxDef_12924 z') :
    aux_sym_9505 W z ⊞₂ (aux_sym_9505 W z' ⊞₂ B.aux_sym_191 W) = aux_sym_9505 W (aux_sym_352 z z') ⊞₂ B.aux_sym_191 W := by
  rw [(aux_sym_9780 h).1, aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_eq_zero_lem_9 B) (aux_lem_2025 ((aux_sym_9660 h.1).on hz)).symm
    (aux_lem_2025 ((aux_sym_9660 h.2.1).on hz')).symm]

theorem eq_of_nnreal_lem_64 {B : aux_sym_788} {x y : W.M.F} (hx : B.aux_sym_7508 x) (hy : B.aux_sym_7508 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.aux_sym_191 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.aux_sym_191 W := by
  rw [aux_sym_7451, aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_20007 (aux_eq_zero_lem_9 B) θ) ((aux_lem_2025 hx).symm.aux_lem_238 θ)
    ((aux_lem_2025 ((aux_sym_6925 B).1.smul θ _ hy)).symm.aux_lem_238 θ)]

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
theorem aux_eq_lem_493 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    (∃ B : aux_sym_788, B.Is e ∧ B.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w) ∧ ∃ B : aux_sym_788, B.Is w ∧ B.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w := by
  have g₁ := (he.aux_sym_352 hw hd).aux_lem_472 (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.aux_sym_352 hw hd).aux_lem_472 (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := aux_sym_788.aux_lem_18055 (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.aux_sym_4795
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := aux_sym_788.aux_lem_18055 (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.aux_sym_4795
  exact ⟨⟨B₁, b₁, by rw [s.aux_sym_1207.2.2, b₂.top, eq_of_finset_lem_426, finsetDef_306]⟩, B₃, b₃, by
    rw [s'.aux_sym_1207.2.2, b₄.top, eq_of_finset_lem_426, finsetDef_306]⟩

omit [W.IsDense] in
theorem aux_lem_12544 (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    AuxNs6681 (I ∪ J) (finsetDef_306 W (I ∪ J) e w) := by
  have g := he.aux_sym_352 hw hd
  have f : auxDef_10189 (fun ω => e ω + w ω) (aux_sym_352 e w) := aux_lem_24822 (aux_sym_352 e w) fun x => x.1 + x.2
  refine (of_finset_lem_31 _).1.box _ (g.aux_sym_7447 ((aux_sym_9660 (g.aux_sym_4795.1.aux_decl_1006 f)).mono f)) _ ?_
  rw [← eq_of_finset_lem_426]
  exact iff_of_finset_lem_6.1 (aux_sym_788.aux_lem_7423 _).2

theorem AuxNs2758.swap (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • finsetDef_306 W (I ∪ J) e w = M w ⊞₂ θ • finsetDef_306 W (I ∪ J) e w := by
  have g := he.aux_sym_352 hw hd
  have f : auxDef_10189 (fun ω => e ω + w ω) (aux_sym_352 e w) := aux_lem_24822 (aux_sym_352 e w) fun x => x.1 + x.2
  have u := aux_sym_3104.1 (aux_lem_29502 g.aux_sym_4795 (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    AuxNs2909 (aux_sym_352 (fun ω => -w ω) fun ω => e ω + w ω))
  have aux_sym_1530 := eq_of_nnreal_lem_301 h.aux_sym_9297.eqv h.le u.1 u.2.2 id
  have on := aux_lem_19688 g.is ((aux_sym_9660 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at aux_sym_1530
  rw [finsetDef_306, ← eq_of_finset_lem_426, eq_of_nnreal_lem_64 (aux_lem_19688 g.is ((h.aux_sym_9297.eqv.aux_sym_35 he.aux_sym_4795).mono (aux_sym_10186 e w))) on,
    eq_of_nnreal_lem_64 (aux_lem_19688 g.is ((h.aux_sym_9297.eqv.aux_sym_35 hw.aux_sym_4795).mono (aux_sym_2975 e w))) on, ← h.neg w hw.aux_sym_4795, ← aux_sym_1530]

theorem AuxNs2758.aux_sym_2786 (h : AuxNs2758 θ M P) (hw : AuxNs2909 w) {B : aux_sym_788} (hB : B.Is w) :
    (M w ⊞₂ θ • B.aux_sym_191 W) ⊞₂ P w = 0 ∧ AuxNs3846 (M w ⊞₂ θ • B.aux_sym_191 W) ∧ B.aux_sym_7508 (M w ⊞₂ θ • B.aux_sym_191 W) := by
  have h_step_32750 := aux_lem_19688 hB (h.aux_sym_9297.eqv.aux_sym_35 hw)
  have h_step_16214 := aux_lem_19688 hB (h.aux_sym_8061.eqv.aux_sym_35 hw)
  refine ⟨?_, (of_nnreal_lem_262 B.aux_sym_2786 ⟨B.aux_sym_3123.1, B.aux_lem_7423.1.aux_sym_6757⟩ ⟨B.aux_sym_3123.2, B.aux_lem_7423.2.aux_sym_6757⟩ (h.aux_sym_9297.aux_sym_3123 w hw)
    (aux_sym_788.aux_lem_21342 h_step_32750) θ).2, (aux_sym_6925 B).1.box _ h_step_32750 _ ((aux_sym_6925 B).1.smul θ _ B.aux_lem_7423.2)⟩
  rw [aux_sym_7494, ← aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_20007 (aux_eq_zero_lem_9 B) θ) ((aux_lem_2025 h_step_16214).symm.aux_lem_238 θ)
    ((aux_lem_2025 h_step_32750).symm.aux_lem_238 θ), h.sum w hw, ← hB.top]
  exact aux_lem_20007 B.aux_sym_2786 θ

theorem AuxNs2758.aux_sym_8686 (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) (hw : AuxStruct27 J w) (hw' : AuxStruct27 J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (aux_sym_5952 : Disjoint J J') :
    aux_sym_6129 (M e ⊞₂ θ • finsetDef_306 W (I ∪ J') e w') (M e ⊞₂ θ • finsetDef_306 W (I ∪ J) e w) = 0 ∧
      aux_sym_6129 (M e ⊞₂ θ • finsetDef_306 W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', aux_sym_5952⟩
  have h_step_24313 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, aux_sym_5952.symm⟩
  constructor
  · let x : aux_sym_1797 → Γ := fun ω => e ω + w ω + w' ω
    have g : AuxStruct27 (I ∪ J ∪ J') (aux_sym_352 w (aux_sym_352 w' x)) := ((he.aux_sym_352 hw hd).aux_sym_352 hw' d₃).aux_lem_472
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨aux_sym_6707, aux_sym_1377, aux_sym_5892⟩ := aux_sym_3104.1 g.aux_sym_4795
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := aux_sym_788.aux_lem_18055 g.is g.aux_sym_4795
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := aux_sym_788.aux_lem_18055 b₂ aux_sym_1377
    have aux_sym_7538 := aux_sym_10186 w (aux_sym_352 w' x)
    have fw' : auxDef_10189 w' (aux_sym_352 w (aux_sym_352 w' x)) := aux_lem_24822 (aux_sym_352 w (aux_sym_352 w' x)) fun y => y.2.1
    have fx : auxDef_10189 x (aux_sym_352 w (aux_sym_352 w' x)) := aux_lem_24822 (aux_sym_352 w (aux_sym_352 w' x)) fun y => y.2.2
    have aux_sym_5807 : ∀ {J J' : Finset aux_sym_247} {w w' : aux_sym_1797 → Γ}, AuxStruct27 J w → AuxStruct27 J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        finsetDef_306 W (I ∪ J) e w = aux_sym_9505 W (aux_sym_352 (fun ω => e ω + w ω + w' ω) w') ⊞₂ finsetDef_215 W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.aux_sym_352 hw hd).aux_sym_352 hw' d₃
      have f : auxDef_10189 (fun ω => e ω + w ω) (aux_sym_352 e w) := aux_lem_24822 (aux_sym_352 e w) fun x => x.1 + x.2
      rw [finsetDef_306, hw'.aux_eq_lem_14088 d₃, ← eq_of_finset_lem_426, aux_eq_lem_15907 (((he.aux_sym_352 hw hd).aux_lem_150 hw' d₃).mono f fun _ _ e => e)
        (aux_lem_2336 g.is fun a b e => f a b (aux_sym_10186 _ _ a b e)) (aux_lem_2336 g.is (aux_sym_2975 _ _))]
      congr 1
      refine aux_eq_lem_12077 (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.aux_sym_191 W = finsetDef_306 W (I ∪ J) e w := by
      rw [s.aux_sym_1207.2.2, b₂.top, eq_of_finset_lem_426, aux_sym_5807 hw hw' hd d₃]
      congr 1
      exact aux_eq_lem_12077 (aux_lem_24822 _ Prod.swap) (aux_lem_24822 _ Prod.swap)
    have n₃ : B₃.aux_sym_191 W = finsetDef_306 W (I ∪ J') e w' := by
      rw [s'.aux_sym_1207.2.2, b₄.top, s.symm.aux_sym_1207.2.2, b₁.top,
        aux_eq_lem_15907 (aux_sym_5892.symm.mono (aux_sym_2975 w' x) fun _ _ e => e) (aux_lem_2336 g.is fx) (aux_lem_2336 g.is aux_sym_7538),
        aux_sym_5807 hw' hw hd' h_step_24313, eq_of_finset_lem_426, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, aux_sym_876]
    exact aux_sym_9868 (h.aux_sym_2786 aux_sym_6707 b₁).2.1 (h.aux_sym_2786 aux_sym_6707 b₁).2.2 (s.aux_lem_11668 (s'.on (h.aux_sym_2786 hw'.aux_sym_4795 b₃).2.2))
  · rw [aux_sym_876]
    exact eq_zero_of_finset_lem_24 h_step_24313.symm (h.aux_sym_8061.aux_sym_3123 w hw.aux_sym_4795) (hw.aux_sym_7447 (h.aux_sym_8061.eqv.aux_sym_35 hw.aux_sym_4795))
      ((of_finset_lem_31 _).1.box _ ((he.aux_sym_7447 (h.aux_sym_9297.eqv.aux_sym_35 he.aux_sym_4795)).mono Finset.subset_union_left) _
        ((of_finset_lem_31 _).1.smul θ _ (aux_lem_12544 he hw' hd')))

theorem AuxNs2758.aux_sym_2528 (h : AuxNs2758 θ M P) (he : AuxStruct27 I e) {J : ℕ → Finset aux_sym_247} {w : ℕ → aux_sym_1797 → Γ}
    (hw : ∀ i, AuxStruct27 (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (aux_sym_5952 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : aux_sym_34 e ξ) (hip : θ * aux_sym_6129 ξ (aux_sym_9505 W e) ≤ aux_sym_6129 ξ (M e)) (n : ℕ) :
    aux_sym_2804 (aux_sym_2528 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) n) ^ 2 ≤ aux_sym_2804 ξ ^ 2 + aux_sym_2804 (P e) ^ 2 / (n + 1) ∧
      dist (aux_sym_2528 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ aux_sym_2804 (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, aux_sym_34 e y → aux_sym_10020.aux_sym_5591 (finsetDef_306 W (I ∪ J i) e (w i)) (aux_sym_9505 W e) y ∧
      finsetDef_306 W (I ∪ J i) e (w i) ⊞₂ aux_sym_9505 W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (aux_eq_lem_493 (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(aux_lem_2025 (aux_lem_19688 hB hy)).symm, aux_eq_zero_lem_9 B⟩
  have aux_sym_2786 : ∀ i, (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (aux_eq_lem_493 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.aux_sym_2786 (hw i).aux_sym_4795 hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • finsetDef_306 W (I ∪ J i) e (w i)) :=
    fun i => aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_20007 (par i hξ).2 θ) ((par i hξ).1.aux_lem_238 θ)
      ((par i (h.aux_sym_9297.eqv.aux_sym_35 he.aux_sym_4795)).1.aux_lem_238 θ)
  simp only [assoc]
  refine dist_le_lem_291 aux_sym_2786 (fun i => ?_) (fun i i' hi => h.aux_sym_8686 he (hw i) (hw i') (hd i) (hd i') (aux_sym_5952 i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : aux_sym_6129 ξ (P (w i)) = 0 := by
      rw [aux_sym_876]
      exact aux_eq_zero_lem_338 ((hw i).aux_lem_150 he (hd i).symm) (h.aux_sym_8061.aux_sym_3123 _ (hw i).aux_sym_4795) (h.aux_sym_8061.eqv.aux_sym_35 (hw i).aux_sym_4795) hξ
    have h₂ := aux_le_lem_7342 (aux_sym_2786 i) ξ
    have h₃ := aux_lem_27896 ξ (M e) (θ • finsetDef_306 W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [eq_of_nnreal_lem_359] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.aux_sym_4795.1 (hw i).aux_sym_4795.1 fun c => (he.aux_sym_4795.2 c).trans ((hw i).aux_sym_4795.2 c).symm
    rw [← (dist_eq_lem_16 (aux_sym_2786 i)).1, ← hg, ← h.aux_sym_8061.eqv g e he.aux_sym_4795, ← aux_sym_2604, aux_sym_5245, aux_sym_2604]

end aux_sym_4249.aux_sym_1256.AuxNs2796
