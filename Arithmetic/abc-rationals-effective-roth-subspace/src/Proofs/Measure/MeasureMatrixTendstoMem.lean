module

public import Proofs.Measure.MeasureMatrixTendstoDefs4
import Proofs.Topology.TendstoNhdsFilterLe15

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
    rw [AuxNs5431.aux_eq_lem_3501 _ φ hS, AuxNs5431.aux_eq_lem_3501 s φ (T.aux_sym_7336 t S hS), AuxNs5431.aux_eq_lem_3501 t _ hS,
      AuxNs5431.aux_eq_lem_969 s t (AuxNs5431.aux_mem_lem_1058 _ hS), sub_sub]
private theorem aux_eq_lem_13423 (t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_9569 (-t) (T.aux_sym_9569 t S) = S := by
  rw [← aux_lem_19528 _ _ hS, neg_add_cancel, aux_eq_lem_845 hS]
private theorem aux_eq_lem_3148 (t : ℝ) (hS : S ∈ T.C ι) : T.aux_sym_9569 t (T.aux_sym_9569 (-t) S) = S := by
  rw [← aux_lem_19528 _ _ hS, add_neg_cancel, aux_eq_lem_845 hS]
private theorem aux_le_lem_4821 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.aux_sym_9569 t S ≤ T.aux_sym_9569 t S' :=
  aux_le_lem_7928 (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS') fun n => (AuxNs5431.aux_le_lem_5036 n _).trans <| by
    rw [AuxNs5431.aux_eq_lem_3501 t _ hS, AuxNs5431.aux_eq_lem_3501 t _ hS']
    exact AuxNs5431.aux_le_lem_3104 t (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_1058 _ hS') (AuxNs5431.aux_le_lem_822 _ h)
theorem aux_sym_4375 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t S ≤ T.aux_sym_9569 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, aux_le_lem_4821 t hS hS'⟩
  simpa only [aux_eq_lem_13423 t hS, aux_eq_lem_13423 t hS'] using aux_le_lem_4821 (-t) (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS') h
private theorem aux_iff_lem_1145 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t S ≤ S' ↔ S ≤ T.aux_sym_9569 (-t) S' := by
  rw [← aux_sym_4375 t hS (T.aux_sym_7336 _ S' hS'), aux_eq_lem_3148 t hS']
private theorem aux_iff_lem_1637 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.aux_sym_9569 t S' ↔ T.aux_sym_9569 (-t) S ≤ S' := by
  rw [← aux_sym_4375 t (T.aux_sym_7336 _ S hS) hS', aux_eq_lem_3148 t hS]
theorem aux_sym_9837 {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.aux_sym_9569 t S ≤ T.aux_sym_9569 s S := by
  rw [← sub_add_cancel t s, aux_lem_19528 _ _ hS]
  exact T.aux_sym_2354 _ (sub_nonneg.2 h) _ (T.aux_sym_7336 s S hS)
theorem aux_eq_lem_13946 (t : ℝ) : T.aux_sym_9569 t (⊥ : T.Sub ι) = ⊥ :=
  AuxNs5431.aux_eq_lem_378 (T.aux_sym_7336 t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [AuxNs5431.aux_eq_lem_3501 t φ (T.bot_mem' ι), aux_sym_3054, aux_sym_3054, bot_sup_eq, bot_sup_eq, AuxNs5431.aux_eq_lem_722]
theorem aux_eq_lem_4766 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t (S ⊔ S') = T.aux_sym_9569 t S ⊔ T.aux_sym_9569 t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS')
  exact le_antisymm
    ((aux_iff_lem_1145 t hs ht).2 (sup_le ((aux_iff_lem_1145 t hS ht).1 le_sup_left) ((aux_iff_lem_1145 t hS' ht).1 le_sup_right)))
    (sup_le (aux_le_lem_4821 t hS hs le_sup_left) (aux_le_lem_4821 t hS' hs le_sup_right))
theorem aux_eq_lem_5686 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.aux_sym_9569 t (S ⊓ S') = T.aux_sym_9569 t S ⊓ T.aux_sym_9569 t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS')
  exact le_antisymm (le_inf (aux_le_lem_4821 t hs hS inf_le_left) (aux_le_lem_4821 t hs hS' inf_le_right))
    ((aux_iff_lem_1637 t ht hs).2 (le_inf ((aux_iff_lem_1637 t ht hS).1 inf_le_left) ((aux_iff_lem_1637 t ht hS').1 inf_le_right)))
theorem aux_sym_10593 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.aux_sym_9569 t (S.map g) = (T.aux_sym_9569 t S).map g := by
  have hg := T.matrix_fld_28 g S hS
  refine AuxNs5431.aux_eq_lem_378 (T.aux_sym_7336 t _ hg) (T.matrix_fld_28 g _ (T.aux_sym_7336 t S hS)) fun φ => ?_
  rw [AuxNs5431.aux_eq_lem_3501 t φ hg, AuxNs5431.eq_of_matrix_lem_344, AuxNs5431.eq_of_matrix_lem_568 t g (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_162 _), AuxNs5431.aux_eq_lem_722,
    AuxNs5431.eq_of_matrix_lem_344, AuxNs5431.aux_eq_lem_3501 t φ hS]
theorem eq_of_matrix_lem_327 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.aux_sym_9569 t (S ⊓ B.aux_sym_254 g) = T.aux_sym_9569 t S ⊓ (T.aux_sym_9569 t B).aux_sym_254 g := by
  have hs := T.aux_sym_1331 g S hS B hB
  have ht := T.aux_sym_1331 g _ (T.aux_sym_7336 t S hS) _ (T.aux_sym_7336 t B hB)
  refine le_antisymm (le_inf (aux_le_lem_4821 t hs hS inf_le_left) (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_))
    ((aux_iff_lem_1637 t ht hs).2 (le_inf ((aux_iff_lem_1637 t ht hS).1 inf_le_left) (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_)))
  · rw [← aux_sym_10593 t g hs]
    exact aux_le_lem_4821 t (T.matrix_fld_28 g _ hs) hB (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right)
  · rw [← aux_sym_10593 _ g ht]
    exact (aux_iff_lem_1637 t (T.matrix_fld_28 g _ ht) hB).1 (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right)
theorem aux_eq_lem_5407 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.aux_sym_9569 t (S.aux_sym_6126 B) = (T.aux_sym_9569 t S).aux_sym_6126 (T.aux_sym_9569 t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.aux_sym_6126 Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← AuxStruct26.Sub.matrix_eq_lem_72, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, AuxStruct26.Sub.aux_lem_78]
  rw [e, e, aux_eq_lem_4766 t (T.matrix_fld_28 _ S hS) (T.matrix_fld_28 _ B hB), aux_sym_10593 t _ hS, aux_sym_10593 t _ hB]
private theorem mem_of_finset_lem {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem eq_of_finset_lem_394 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.aux_sym_9569 t (s.sup A) = s.sup fun j => T.aux_sym_9569 t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_eq_lem_13946 t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, aux_eq_lem_4766 t (h j) (mem_of_finset_lem s h), ih]
private theorem matrix_finset_eq_lem_2 (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (matrixDef_26 ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => AuxStruct26.Sub.aux_iff_lem_77.2 (AuxStruct26.Sub.aux_lem_614.1 hx j))
    (AuxStruct26.Sub.finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (matrixDef_26 ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using AuxStruct26.Sub.le_of_matrix_lem_94 (matrixDef_26 ℤ fun _ : Unit => j).transpose n
theorem aux_lem_26 {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [matrix_finset_eq_lem_2]
  exact mem_of_finset_lem _ fun _ => T.matrix_fld_28 _ n h
theorem aux_mem_lem_358 {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := AuxStruct262.aux_lem_26 h
theorem aux_lem_31648 (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.aux_sym_9569 t (n.pow ι) = (T.aux_sym_9569 t n).pow ι := by
  rw [matrix_finset_eq_lem_2, matrix_finset_eq_lem_2, eq_of_finset_lem_394 t _ fun _ => T.matrix_fld_28 _ n h]
  simp only [aux_sym_10593 t _ h]
theorem aux_eq_lem_16223 (n : T.Sub Unit) : n.pow Unit = n := AuxStruct26.Sub.aux_eq_lem_16223 n
theorem mem_of_matrix_lem_32 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    AuxStruct26.Sub.aux_decl_369 v V ∈ T.C ι := mem_of_finset_lem _ fun i => T.matrix_fld_28 _ _ (h i)
theorem eq_of_matrix_lem_873 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.aux_sym_9569 t (AuxStruct26.Sub.aux_decl_369 v V) = AuxStruct26.Sub.aux_decl_369 v fun i => T.aux_sym_9569 t (V i) :=
  (eq_of_finset_lem_394 t _ fun i => T.matrix_fld_28 _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => aux_sym_10593 t _ (h i))
theorem aux_mem_lem_1060 (t : ℝ) (hS : S ∈ T.L ι) : T.aux_sym_9569 t S ∈ T.L ι := AuxNs5431.aux_mem_lem_1060 t hS
private theorem tendsto_nhds_lem_62 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := AuxNs5431.aux_mono_lem_134 S S'
  rw [AuxNs5431.i_sup_eq_lem_47 hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem aux_eq_lem_9031 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.aux_sym_9569 t S) (T.aux_sym_9569 t S') = T.rel S S' := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_62 (T.aux_sym_7336 t S hS) (T.aux_sym_7336 t S' hS'))
    (((tendsto_nhds_lem_62 hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [AuxNs5431.aux_eq_lem_3501 t φ hS, AuxNs5431.aux_eq_lem_3501 t φ hS', AuxNs5431.aux_eq_lem_11472 t (AuxNs5431.aux_mem_lem_1058 _ hS) (AuxNs5431.aux_mem_lem_1058 _ hS'), sub_eq_add_neg]
  rfl
theorem card_eq_lem_172 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toAuxStruct262.aux_sym_10069 (T.aux_sym_9569 t S) = T.toAuxStruct262.aux_sym_10069 S - t * Fintype.card ι := by
  rw [AuxNs5431.aux_eq_lem_4330 t hS, AuxStruct262.aux_eq_lem_10937, neg_mul, sub_eq_add_neg]
theorem aux_iff_lem_990 (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, AuxNs5431.aux_mem_lem_224 hS⟩
theorem aux_ne_lem_189 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := AuxNs5431.aux_ne_lem_189 hS
theorem tendsto_nhds_lem_41 (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toAuxStruct262.aux_sym_10069 (T.aux_sym_3054 φ S)) atTop (𝓝 (T.toAuxStruct262.aux_sym_10069 S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.aux_sym_9569 φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.toAuxStruct262.aux_sym_10069 S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := AuxStruct262.aux_eq_lem_9990 (N := T.toAuxStruct262) ⟨_, AuxNs5431.aux_mem_lem_1058 φ (T.fld_1412 ι hS)⟩ ⟨S, hS⟩
  rw [T.aux_sym_7315 (AuxNs5431.aux_le_lem_5036 φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.toAuxStruct318.aux_eq_lem_3497 _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem tendsto_nhds_lem_281 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.aux_sym_3054 φ S) (T.aux_sym_3054 φ S')) atTop (𝓝 (T.rel S S')) := tendsto_nhds_lem_62 hS hS'
theorem aux_eq_lem_10697 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.aux_sym_204 S S' = T.toAuxStruct262.aux_sym_10069 S - T.toAuxStruct262.aux_sym_10069 S' :=
  (AuxStruct262.aux_eq_lem_9990 (N := T.toAuxStruct262) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem aux_eq_lem_2378 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (aux_sym_9607 : T.rel S' D ≠ ∞) :
    T.aux_sym_204 S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.fld_2898] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at aux_sym_9607
  rw [aux_sym_204, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add aux_sym_9607.1 aux_sym_9607.2, inf_comm S' S]
  ring
theorem aux_eq_lem_15491 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.aux_sym_204 S U = T.aux_sym_204 S S' + T.aux_sym_204 S' U := by
  have aux_sym_9607 : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.aux_le_lem_7259 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.fld_2898]
    · rw [T.fld_2898]
      exact T.toAuxStruct318.aux_le_lem_5168 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, aux_sym_9607⟩) (T.aux_le_lem_7259 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [aux_eq_lem_2378 l₁ inf_le_right (fin S h₁) (fin U h₄), aux_eq_lem_2378 l₁ l₂ (fin S h₁) aux_sym_9607,
    aux_eq_lem_2378 l₂ inf_le_right aux_sym_9607 (fin U h₄)]
  ring
theorem tendsto_nhds_lem_95 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.AuxNs4482 (Set.range A) (T.aux_sym_9910 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.aux_sym_3054 φ (T.aux_sym_9910 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := AuxNs5431.tendsto_nhds_exists_lem_11 hA anti
  rw [AuxNs5431.aux_eq_lem_16206 hS]
  exact ⟨hS, lim⟩
theorem tendsto_nhds_of_nnreal_lem_14 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.AuxNs1647 (Set.range A) (T.auxDef_54 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.auxDef_54 (Set.range A)) (T.aux_sym_3054 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := AuxNs5431.tendsto_nhds_exists_of_nnreal_lem hA mono hU le
  rw [AuxNs5431.aux_eq_lem_3211 hS]
  exact ⟨hS, lim⟩
end aux_sym_223

end aux_sym_4249
