module

public import Proofs.Measure.MeasureIntegrableMatrixDefs2
import Proofs.Matrix.MatrixAlgHomZmodMem2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 MatrixAlgHomNs2
set_option warn.classDefReducibility false
universe u

namespace aux_sym_223

structure aux_sym_5890 (T : aux_sym_223) (K : Type) [Field K] where
  M : aux_sym_3844.{0} K
  mass : M.aux_sym_127 = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  fld_1942 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → aux_sym_3844.aux_sym_6360 (M := M) (ρ S) = T.aux_sym_332 S
  fld_821 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.aux_sym_3054 1 S) = ρ S
  fld_635 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrix_fld_8 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (aux_sym_9362 K t)
  matrix_fld_7 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.aux_sym_3054 1 S ⊓ (T.aux_sym_3054 1 B).aux_sym_254 t) = ρ S ⊓ (ρ B).aux_sym_254 (aux_sym_9362 K t)
  fld_2219 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.aux_sym_6126 B) = ((ρ S).aux_sym_6126 (ρ B) : M.Sub (ι ⊕ κ))

section h_step_27753
variable {T : aux_sym_223} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def aux_sym_205 (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.aux_sym_3054 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem aux_eq_lem_8843 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (aux_sym_205 l S) = T.aux_sym_3054 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.aux_sym_3054 1 S)).2 ⟨aux_mem_lem_1058 hS, le_sup_right, aux_lem_28334 ho⟩
  have e : sSup {Y | l.above Y ≤ T.aux_sym_3054 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def comapDef_15 (l : Lift T K) : T.aux_sym_5890 K where
  M := l.M
  mass := l.aux_sym_127
  ρ := aux_sym_205 l
  surj B := ⟨l.above B, l.aux_sym_208 B, l.aux_le_lem_7226 B,
    l.above.injective ((aux_eq_lem_8843 l (l.aux_sym_208 B) (l.aux_le_lem_7226 B)).trans (aux_eq_lem_6432 (l.aux_sym_7602 B)))⟩
  fld_1942 S hS ho := by rw [l.aux_sym_6360, aux_eq_lem_8843 l hS ho, aux_sym_332, aux_sym_3054, T.aux_eq_lem_15046, aux_sym_332]
  fld_821 S hS ho := l.above.injective <| by
    rw [aux_eq_lem_8843 l (aux_mem_lem_1058 hS) (aux_lem_28334 ho), aux_eq_lem_8843 l hS ho]
    exact aux_eq_lem_6432 le_sup_right
  fld_635 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [aux_eq_lem_8843 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.aux_eq_lem_13751, aux_eq_lem_8843 l hS ho,
      aux_eq_lem_8843 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrix_fld_8 t S hS ho := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.matrix_fld_28 t S hS) (le_of_matrix_lem_27 t ho), l.map, aux_eq_lem_8843 l hS ho, aux_sym_3054, aux_sym_3054,
      AuxStruct26.Sub.of_matrix_lem_4,
      sup_assoc, sup_eq_right.2 (le_of_matrix_lem_175 t)]
  matrix_fld_7 t S hS ho B hB ho' := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.aux_sym_1331 t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB)) (inf_le_of_left_le (aux_lem_28334 ho)),
      l.aux_eq_lem_12681, l.comap, aux_eq_lem_8843 l hS ho, aux_eq_lem_8843 l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (aux_lem_28334 ho))]
    exact aux_eq_lem_6432 (le_inf le_sup_right (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((le_of_matrix_lem_175 t).trans le_sup_right)))
  fld_2219 S hS ho B hB ho' := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.fld_1739 S hS B hB) (aux_le_lem_3833 ho ho'), l.aux_eq_lem_1281, aux_eq_lem_8843 l hS ho,
      aux_eq_lem_8843 l hB ho', aux_sym_3054, aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.aux_eq_lem_4716, ← aux_eq_lem_8350]
end h_step_27753

theorem aux_nonempty_lem_6 (T : aux_sym_223) (h : T.matrixDef_262) : Nonempty (T.aux_sym_5890 ℚ) :=
  (aux_nonempty_lem_5 h).map comapDef_15
theorem zmod_nonempty_of_prime_lem_2 (T : aux_sym_223) (P : ℕ) [Fact P.Prime] (h : T.AuxNs4 P) :
    Nonempty (T.aux_sym_5890 (ZMod P)) :=
  (zmod_nonempty_of_prime_lem P h).map comapDef_15
namespace aux_sym_5890
variable {T : aux_sym_223} {K : Type} [Field K] (r : T.aux_sym_5890 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_eq_lem_8404 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem aux_eq_lem_11286 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.aux_sym_3054 1 S') := by
  have e : T.rel (S ⊔ T.aux_sym_3054 1 S') (low T ι) =
      T.rel S (T.aux_sym_3054 1 S') + T.rel (T.aux_sym_3054 1 S') (low T ι) := by
    rw [T.rel_add (B := T.aux_sym_3054 1 S') le_sup_right le_sup_right, T.aux_eq_lem_15046]
  have fin := aux_ne_lem_113 (sup_le ho (aux_lem_28334 ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.fld_1942 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.fld_635 S hS ho S' hS' ho'] at l1
  rw [aux_sym_3054] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (aux_sym_3844.aux_ne_lem_71 _ _) fin.1, aux_sym_3844.aux_eq_lem_6490,
    AuxStruct315.aux_eq_lem_12754,
    aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, l1, r.fld_1942 S' hS' ho', aux_sym_332, aux_sym_332, ← T.aux_eq_lem_15046 S',
    ← T.aux_eq_lem_15046 (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem aux_eq_lem_10903 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.fld_1942 _ (T.bot_mem' ι) bot_le
  rw [aux_lem_25738.2, aux_sym_3844.aux_sym_6360, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (aux_sym_3844.aux_ne_lem_71 _ _)))
private theorem le_of_finset_lem_59 (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.aux_eq_lem_10903, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.fld_635 _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem eq_of_matrix_lem_680 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (AuxStruct26.Sub.aux_decl_369 v V) = AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 K v) fun i => r.ρ (V i) := by
  exact (r.le_of_finset_lem_59 _ _ fun i => ⟨T.matrix_fld_28 _ _ (h i).1, le_of_matrix_lem_27 _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.matrix_fld_8 _ _ (h i).1 (h i).2)
section AuxStruct247
variable {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem aux_le_lem_10360 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.aux_sym_85 g hS aux_mem_lem_2553).2 ho
private theorem aux_eq_lem_4864 (hS : S ∈ T.C ι) : a.app g (T.aux_sym_3054 1 S) = T.aux_sym_3054 1 (a.app g S) := by
  rw [aux_sym_3054, aux_sym_3054, a.sup g S hS _ (T.aux_sym_7336 1 _ aux_mem_lem_2553), a.aux_eq_lem_2090]
private theorem aux_le_lem_5861 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.aux_eq_lem_11286 (a.mem g S hS) (aux_le_lem_10360 a g hS ho) (a.mem g S' hS')
    (aux_le_lem_10360 a g hS' ho')).trans
      (T.aux_sym_7315 (((a.aux_sym_85 g hS (aux_mem_lem_1058 hS')).2 ?_).trans_eq (aux_eq_lem_4864 a g hS'))))
  exact T.strict ((r.aux_eq_lem_11286 hS ho hS' ho').symm.trans (r.M.aux_sym_7315 h))
private def aux_decl_44 (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem aux_eq_lem_9840 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.aux_decl_44 a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, h_step_6475, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.aux_le_lem_5861 a g h0 h_step_6475 hS ho e.le) (r.aux_le_lem_5861 a g hS ho h0 h_step_6475 e.ge)
private theorem aux_eq_lem_132 : r.aux_decl_44 a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.aux_eq_lem_8404, r.aux_eq_lem_9840 a g aux_mem_lem_2553 le_rfl, a.o]
private theorem aux_eq_lem_47 : r.aux_decl_44 a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.aux_eq_lem_10903, r.aux_eq_lem_9840 a g (T.bot_mem' ι) bot_le, a.aux_decl_417]
private theorem aux_eq_lem_281 (X Y : r.M.Sub ι) : r.aux_decl_44 a g (X ⊔ Y) = r.aux_decl_44 a g X ⊔ r.aux_decl_44 a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.fld_635 S hS ho S' hS' ho', r.aux_eq_lem_9840 a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.aux_eq_lem_9840 a g hS ho, r.aux_eq_lem_9840 a g hS' ho', a.sup g S hS S' hS',
    r.fld_635 _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho) _ (a.mem g S' hS') (aux_le_lem_10360 a g hS' ho')]
private theorem eq_of_matrix_lem_3 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.aux_decl_44 a g (X.map (aux_sym_9362 K t)) = (r.aux_decl_44 a g X).map (aux_sym_9362 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrix_fld_8 t S hS ho, r.aux_eq_lem_9840 a g (T.matrix_fld_28 t S hS) (le_of_matrix_lem_27 t ho), r.aux_eq_lem_9840 a g hS ho,
    a.map g t S hS, r.matrix_fld_8 t _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho)]
private theorem eq_of_matrix_lem_147 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.aux_decl_44 a g (X ⊓ Y.aux_sym_254 (aux_sym_9362 K t)) = r.aux_decl_44 a g X ⊓ (r.aux_decl_44 a g Y).aux_sym_254 (aux_sym_9362 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrix_fld_7 t S hS ho B hB ho',
    r.aux_eq_lem_9840 a g (T.aux_sym_1331 t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB)) (inf_le_of_left_le (aux_lem_28334 ho)),
    r.aux_eq_lem_9840 a g hS ho, r.aux_eq_lem_9840 a g hB ho', a.aux_sym_1331 g t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB),
    aux_eq_lem_4864 a g hS, aux_eq_lem_4864 a g hB,
    r.matrix_fld_7 t _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho) _ (a.mem g B hB) (aux_le_lem_10360 a g hB ho')]
private theorem aux_eq_lem_215 (X Y : r.M.Sub ι) : r.aux_decl_44 a g (X ⊓ Y) = r.aux_decl_44 a g X ⊓ r.aux_decl_44 a g Y := by
  classical
  have e : aux_sym_9362 K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.eq_of_matrix_lem_147 a g 1 X Y
  rwa [e, AuxStruct26.Sub.aux_lem_27450, AuxStruct26.Sub.aux_lem_27450] at h
private theorem eq_of_matrix_lem_883 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.aux_decl_44 a g (Y.aux_sym_254 (aux_sym_9362 K t)) = (r.aux_decl_44 a g Y).aux_sym_254 (aux_sym_9362 K t) := by
  simpa only [top_inf_eq, r.aux_eq_lem_132] using r.eq_of_matrix_lem_147 a g t ⊤ Y
end AuxStruct247

theorem aux_lem_23046 (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.AuxStruct247 Γ) :
    ∃ b : AuxStruct26.AuxStruct247 Γ r.M.toAuxStruct26,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), aux_sym_3844.aux_sym_6360 (M := r.M) ((b.hom g).app ι B) = aux_sym_3844.aux_sym_6360 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, aux_sym_9362 K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.toAuxStruct26.Hom r.M.toAuxStruct26 := fun g =>
    { app := fun ι _ =>
        { toFun := r.aux_decl_44 a g
          map_sup' := r.aux_eq_lem_281 a g
          map_inf' := r.aux_eq_lem_215 a g
          map_top' := r.aux_eq_lem_132 a g
          map_bot' := r.aux_eq_lem_47 a g }
      aux_sym_2216 := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.eq_of_matrix_lem_3 a g t' X
      matrix_fld_24 := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.eq_of_matrix_lem_883 a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.aux_eq_lem_9840 a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.aux_eq_lem_9840 a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.aux_decl_44 a (g * h) (r.ρ S) = r.aux_decl_44 a g (r.aux_decl_44 a h (r.ρ S))
    rw [r.aux_eq_lem_9840 a _ hS ho, r.aux_eq_lem_9840 a h hS ho, r.aux_eq_lem_9840 a g (a.mem h S hS) (aux_le_lem_10360 a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show aux_sym_3844.aux_sym_6360 (r.aux_decl_44 a g (r.ρ S)) = _
    rw [r.aux_eq_lem_9840 a g hS ho, r.fld_1942 _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho), r.fld_1942 S hS ho, aux_sym_332, aux_sym_332,
      ← a.rel g S hS _ (T.aux_sym_7336 1 _ aux_mem_lem_2553), a.aux_eq_lem_2090]
end aux_sym_5890
end aux_sym_223

end aux_sym_4249
