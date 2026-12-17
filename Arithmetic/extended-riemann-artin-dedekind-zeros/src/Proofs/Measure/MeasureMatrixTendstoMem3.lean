module
public import Proofs.Measure.MeasureMatrixTendstoDefs4
import Proofs.Topology.TendstoEventuallyNhdsLe13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_223
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem aux_mem_lem_2553 : T.o.pow ι ∈ T.C ι := T.fld_1412 ι (T.aux_sym_2712 ι)
theorem aux_le_lem_7928 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.aux_sym_3054 φ S') : S ≤ S' :=
  AuxNs5431.aux_le_lem_7928 hS hS' h
theorem aux_eq_lem_845 (hS : S ∈ T.C ι) : T.aux_sym_9569 0 S = S :=
  AuxNs5431.aux_eq_lem_378 (T.aux_sym_7336 0 S hS) hS fun φ => by
    rw [AuxNs5431.aux_eq_lem_3501 0 φ hS, AuxNs5431.aux_eq_lem_1753 (AuxNs5431.aux_mem_lem_1058 _ hS), sub_zero]
theorem aux_lem_19528 (s t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_9569 (s + t) S = T.aux_sym_9569 s (T.aux_sym_9569 t S) :=
  AuxNs5431.aux_eq_lem_378 (T.aux_sym_7336 _ S hS) (T.aux_sym_7336 s _ (T.aux_sym_7336 t S hS)) fun φ => by
    rw [AuxNs5431.aux_eq_lem_3501 (s + t) φ hS, AuxNs5431.aux_eq_lem_3501 s φ (T.aux_sym_7336 t S hS), AuxNs5431.aux_eq_lem_3501 t _ hS,
      AuxNs5431.aux_eq_lem_969 s t (AuxNs5431.aux_mem_lem_1058 _ hS), sub_sub]
private theorem aux_eq_lem_13423 (t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_9569 (-t) (T.aux_sym_9569 t S) = S := by
  rw [← aux_lem_19528 _ _ hS, neg_add_cancel, aux_eq_lem_845 hS]
private theorem aux_le_lem_4821 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.aux_sym_9569 t S ≤ T.aux_sym_9569 t S' :=
  aux_le_lem_7928 (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS') fun n => by
    rw [AuxNs5431.aux_eq_lem_3501 t _ hS']
    exact ((AuxNs5431.aux_le_lem_5036 (n : ℝ) _).trans (AuxNs5431.aux_eq_lem_3501 t _ hS).le).trans <|
      AuxNs5431.aux_le_lem_3104 t (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_1058 _ hS') (AuxNs5431.aux_le_lem_822 _ h)
theorem aux_sym_4375 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t S ≤ T.aux_sym_9569 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, aux_le_lem_4821 t hS hS'⟩
  have := aux_le_lem_4821 (-t) (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS') h
  rwa [aux_eq_lem_13423 t hS, aux_eq_lem_13423 t hS'] at this
theorem aux_sym_9837 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.aux_sym_9569 t S ≤ T.aux_sym_9569 s S := by
  rw [show t = s + (t - s) by ring, aux_lem_19528 s _ hS]
  exact aux_le_lem_4821 s (T.aux_sym_7336 _ S hS) hS (T.aux_sym_2354 _ (sub_nonneg.2 h) S hS)
private theorem aux_iff_lem_1145 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t S ≤ S' ↔ S ≤ T.aux_sym_9569 (-t) S' := by
  rw [← aux_sym_4375 (-t) (T.aux_sym_7336 t S hS) hS', aux_eq_lem_13423 t hS]
private theorem aux_iff_lem_1637 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.aux_sym_9569 t S' ↔ T.aux_sym_9569 (-t) S ≤ S' := by
  rw [← aux_sym_4375 (-t) hS (T.aux_sym_7336 t S' hS'), aux_eq_lem_13423 t hS']
theorem aux_eq_lem_13946 (t : ℝ) : T.aux_sym_9569 t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((aux_iff_lem_1145 t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem aux_eq_lem_4766 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t (S ⊔ S') = T.aux_sym_9569 t S ⊔ T.aux_sym_9569 t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS')
  exact le_antisymm
    ((aux_iff_lem_1145 t h h').2 (sup_le ((aux_iff_lem_1145 t hS h').1 le_sup_left) ((aux_iff_lem_1145 t hS' h').1 le_sup_right)))
    (sup_le (aux_le_lem_4821 t hS h le_sup_left) (aux_le_lem_4821 t hS' h le_sup_right))
theorem aux_eq_lem_5686 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t (S ⊓ S') = T.aux_sym_9569 t S ⊓ T.aux_sym_9569 t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS')
  exact le_antisymm (le_inf (aux_le_lem_4821 t h hS inf_le_left) (aux_le_lem_4821 t h hS' inf_le_right))
    ((aux_iff_lem_1637 t h' h).2 (le_inf ((aux_iff_lem_1637 t h' hS).1 inf_le_left) ((aux_iff_lem_1637 t h' hS').1 inf_le_right)))
theorem aux_sym_10593 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.aux_sym_9569 t (S.map g) = (T.aux_sym_9569 t S).map g := by
  have hg := T.matrix_fld_28 g S hS
  refine AuxNs5431.aux_eq_lem_378 (T.aux_sym_7336 t _ hg) (T.matrix_fld_28 g _ (T.aux_sym_7336 t S hS)) fun φ => ?_
  rw [AuxNs5431.aux_eq_lem_3501 t φ hg, AuxNs5431.eq_of_matrix_lem_344 (φ - t) g S,
    AuxNs5431.eq_of_matrix_lem_568 t g (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_162 _), AuxNs5431.aux_eq_lem_722,
    ← AuxNs5431.aux_eq_lem_3501 t φ hS, AuxNs5431.eq_of_matrix_lem_344 φ g (T.aux_sym_9569 t S)]
private theorem iff_of_matrix_lem_19 (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.aux_sym_9569 t A).aux_sym_254 g ↔ T.aux_sym_9569 (-t) X ≤ A.aux_sym_254 g := by
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, ← AuxStruct26.Sub.iff_of_matrix_lem_7, ← aux_sym_10593 _ g hX, aux_iff_lem_1637 t (T.matrix_fld_28 g X hX) hA]
theorem eq_of_matrix_lem_327 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.aux_sym_9569 t (S ⊓ B.aux_sym_254 g) = T.aux_sym_9569 t S ⊓ (T.aux_sym_9569 t B).aux_sym_254 g := by
  have hL := T.aux_sym_1331 g S hS B hB
  have hR := T.aux_sym_1331 g _ (T.aux_sym_7336 t S hS) _ (T.aux_sym_7336 t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, iff_of_matrix_lem_19 t g (T.aux_sym_7336 t _ hL) hB, aux_eq_lem_13423 t hL]
    exact ⟨aux_le_lem_4821 t hL hS inf_le_left, inf_le_right⟩
  · rw [aux_iff_lem_1637 t hR hL, le_inf_iff, ← iff_of_matrix_lem_19 t g hR hB]
    exact ⟨(aux_iff_lem_1637 t hR hS).1 inf_le_left, inf_le_right⟩
theorem aux_eq_lem_5407 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.aux_sym_9569 t (S.aux_sym_6126 B) = (T.aux_sym_9569 t S).aux_sym_6126 (T.aux_sym_9569 t B) := by
  have hL := T.fld_1739 S hS B hB
  have hR := T.fld_1739 _ (T.aux_sym_7336 t S hS) _ (T.aux_sym_7336 t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.aux_sym_9569 t A).aux_sym_6126 (T.aux_sym_9569 t B') ↔ T.aux_sym_9569 (-t) X ≤ A.aux_sym_6126 B') := by
    intro X hX A B' hA hB'
    rw [AuxStruct26.Sub.aux_eq_lem_12568, AuxStruct26.Sub.aux_eq_lem_12568, le_inf_iff, le_inf_iff, iff_of_matrix_lem_19 t _ hX hA, iff_of_matrix_lem_19 t _ hX hB']
  refine le_antisymm ((key (T.aux_sym_7336 t _ hL) hS hB).2 (aux_eq_lem_13423 t hL).le) ?_
  exact (aux_iff_lem_1637 t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem aux_eq_lem_16223 (n : T.Sub Unit) : n.pow Unit = n := AuxStruct26.Sub.aux_eq_lem_16223 n
private theorem mem_of_finset_lem {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem eq_of_finset_lem_394 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.aux_sym_9569 t (s.sup A) = s.sup fun j => T.aux_sym_9569 t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_eq_lem_13946 t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, aux_eq_lem_4766 t (h j) (mem_of_finset_lem s h), ih]
theorem mem_of_matrix_lem_32 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    AuxStruct26.Sub.aux_decl_369 v V ∈ T.C ι :=
  mem_of_finset_lem _ fun i => T.matrix_fld_28 _ _ (h i)
theorem eq_of_matrix_lem_873 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.aux_sym_9569 t (AuxStruct26.Sub.aux_decl_369 v V) = AuxStruct26.Sub.aux_decl_369 v fun i => T.aux_sym_9569 t (V i) := by
  unfold AuxStruct26.Sub.aux_decl_369
  rw [eq_of_finset_lem_394 t Finset.univ (A := fun i => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (V i)) fun i =>
    T.matrix_fld_28 _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => aux_sym_10593 t _ (h i)
private theorem aux_eq_lem_3117 [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = AuxStruct26.Sub.aux_decl_369 (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [AuxStruct26.Sub.aux_lem_486]
    refine AuxStruct26.Sub.finset_le_of_matrix_sum_lem (fun j => aux_sym_10991 ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => AuxStruct26.Sub.aux_sym_139 (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, aux_sym_10991, Matrix.one_apply]
  · have := AuxStruct26.Sub.le_of_matrix_lem_94 (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [AuxStruct26.Sub.aux_eq_lem_16223] at this
theorem aux_lem_26 {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact aux_eq_lem_3117 (ι := ι) n ▸ mem_of_matrix_lem_32 1 fun _ => h
theorem aux_mem_lem_358 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toAuxStruct262.aux_lem_26 h
theorem aux_lem_31648 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.aux_sym_9569 t (n.pow ι) = (T.aux_sym_9569 t n).pow ι := by
  classical
  rw [aux_eq_lem_3117, eq_of_matrix_lem_873 t 1 fun _ => h, aux_eq_lem_3117]
theorem aux_mem_lem_1060 (t : ℝ) (hS : S ∈ T.L ι) : T.aux_sym_9569 t S ∈ T.L ι := AuxNs5431.aux_mem_lem_1060 t hS
private theorem i_sup_eq_lem_9 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S') := by
  rw [AuxNs5431.i_sup_eq_lem_47 hS hS']
  exact (AuxNs5431.aux_mono_lem_134 S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem aux_eq_lem_9031 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.aux_sym_9569 t S) (T.aux_sym_9569 t S') = T.rel S S' := by
  rw [i_sup_eq_lem_9 (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS'), i_sup_eq_lem_9 hS hS']
  simp_rw [AuxNs5431.aux_eq_lem_3501 t _ hS, AuxNs5431.aux_eq_lem_3501 t _ hS',
    AuxNs5431.aux_eq_lem_11472 t (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_1058 _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S'))
theorem card_eq_lem_172 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 t S) = T.toAuxStruct262.aux_sym_10069 S - t * Fintype.card ι := by
  rw [AuxNs5431.aux_eq_lem_4330 t hS, AuxStruct262.aux_eq_lem_10937]
  ring
theorem aux_iff_lem_990 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, AuxNs5431.aux_mem_lem_224 hS⟩
theorem aux_ne_lem_189 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := AuxNs5431.aux_ne_lem_189 hS
theorem aux_eq_lem_10697 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.aux_sym_204 S S' = T.toAuxStruct262.aux_sym_10069 S - T.toAuxStruct262.aux_sym_10069 S' :=
  (AuxStruct262.aux_eq_lem_9990 ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem tendsto_nhds_lem_41 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 φ S)) atTop (𝓝 (T.toAuxStruct262.aux_sym_10069 S)) := by
  have e : ∀ φ : ℝ, T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 φ S) = T.toAuxStruct262.aux_sym_10069 S + (T.rel (T.aux_sym_3054 φ S) S).toReal := fun φ => by
    have := aux_eq_lem_10697 (AuxNs5431.aux_mem_lem_1058 φ (T.fld_1412 ι hS)) hS
    rw [aux_sym_204, T.aux_sym_7315 (AuxNs5431.aux_le_lem_5036 φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.aux_sym_3054 φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.aux_le_lem_7067 (T.aux_sym_9569 φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toAuxStruct262.aux_sym_10069 S)
theorem tendsto_nhds_lem_281 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [i_sup_eq_lem_9 hS hS']
  exact tendsto_atTop_iSup (AuxNs5431.aux_mono_lem_134 S S')
private theorem aux_eq_lem_2378 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (aux_sym_9607 : T.rel S' D ≠ ∞) : T.aux_sym_204 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.fld_2898] at e
  rw [T.fld_2898, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at aux_sym_9607
  rw [aux_sym_204, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add aux_sym_9607.1 aux_sym_9607.2]
  ring
theorem aux_eq_lem_15491 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.aux_sym_204 S U = T.aux_sym_204 S S' + T.aux_sym_204 S' U := by
  have aux_sym_9805 : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.aux_le_lem_7259 _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.fld_2898]
    exact aux_sym_9805 h₂ (by rw [T.fld_2898]; exact aux_sym_9805 h₁ h₃)
  have aux_sym_8429 : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have aux_sym_1596 : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [aux_eq_lem_2378 aux_sym_8429 aux_sym_1596 (aux_sym_9805 h₁ f') (aux_sym_9805 h₄ f'), aux_eq_lem_2378 aux_sym_8429 inf_le_left (aux_sym_9805 h₁ f') f',
    aux_eq_lem_2378 inf_le_left aux_sym_1596 f' (aux_sym_9805 h₄ f')]
  ring
theorem tendsto_nhds_lem_95 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.AuxNs4482 (Set.range A) (T.aux_sym_9910 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.aux_sym_3054 φ (T.aux_sym_9910 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := AuxNs5431.tendsto_nhds_exists_lem_11 hA anti
  exact AuxNs5431.aux_eq_lem_16206 h ▸ ⟨h, lim⟩
theorem tendsto_nhds_of_nnreal_lem_14 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.AuxNs1647 (Set.range A) (T.auxDef_54 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.auxDef_54 (Set.range A)) (T.aux_sym_3054 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := AuxNs5431.tendsto_nhds_exists_of_nnreal_lem hA mono hU le
  exact AuxNs5431.aux_eq_lem_3211 h ▸ ⟨h, lim⟩
end aux_sym_223

end aux_sym_4249
