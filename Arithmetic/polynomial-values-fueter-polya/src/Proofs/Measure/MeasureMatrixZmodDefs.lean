module

public import Proofs.Measure.MeasureIntegrableMatrixDefs
import Proofs.Matrix.MatrixAlgHomZmodMem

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
  fld_2219 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.aux_sym_6126 B) = ((ρ S).aux_sym_6126 (ρ B) : M.Sub (ι ⊕ κ))

section h_step_27753
variable {T : aux_sym_223} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def aux_sym_205 (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.aux_sym_3054 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem aux_eq_lem_8843 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (aux_sym_205 l S) = T.aux_sym_3054 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.aux_sym_3054 1 S)).2 ⟨aux_mem_lem_1058 hS, le_sup_right, aux_lem_28334 ho⟩
  have e : aux_sym_205 l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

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
    rw [aux_eq_lem_8843 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.aux_eq_lem_13751, aux_eq_lem_8843 l hS ho, aux_eq_lem_8843 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrix_fld_8 t S hS ho := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.matrix_fld_28 t S hS) (le_of_matrix_lem_27 t ho), l.map, aux_eq_lem_8843 l hS ho, aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4,
      sup_assoc, sup_eq_right.2 (le_of_matrix_lem_175 t)]
  matrix_fld_7 t S hS ho B hB ho' := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.aux_sym_1331 t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB)) (inf_le_of_left_le (aux_lem_28334 ho)), l.aux_eq_lem_12681,
      l.comap, aux_eq_lem_8843 l hS ho, aux_eq_lem_8843 l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (aux_lem_28334 ho))]
    exact aux_eq_lem_6432 (le_inf le_sup_right (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ((le_of_matrix_lem_175 t).trans le_sup_right)))
  fld_2219 S hS ho B hB ho' := l.above.injective <| by
    rw [aux_eq_lem_8843 l (T.fld_1739 S hS B hB) (aux_le_lem_3833 ho ho'), l.aux_eq_lem_1281, aux_eq_lem_8843 l hS ho,
      aux_eq_lem_8843 l hB ho', aux_sym_3054, aux_sym_3054, aux_sym_3054, AuxStruct26.Sub.aux_eq_lem_4716, ← aux_eq_lem_8350]
end h_step_27753

theorem aux_nonempty_lem_6 (T : aux_sym_223) (h : T.matrixDef_262) : Nonempty (T.aux_sym_5890 ℚ) :=
  (aux_nonempty_lem_5 h).map comapDef_15
theorem zmod_nonempty_of_prime_lem_2 (T : aux_sym_223) (P : ℕ) [Fact P.Prime] (h : T.AuxNs4 P) :
    Nonempty (T.aux_sym_5890 (ZMod P)) := (zmod_nonempty_of_prime_lem P h).map comapDef_15

namespace aux_sym_5890
variable {T : aux_sym_223} {K : Type} [Field K] (r : T.aux_sym_5890 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_eq_lem_8404 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem aux_eq_lem_11286 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.aux_sym_3054 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.aux_sym_3054 1 S') + T.rel S' (low T ι) := by
    rw [← T.aux_eq_lem_15046, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.aux_eq_lem_15046, T.aux_eq_lem_15046, aux_sym_3054]
  have fin : T.rel S (T.aux_sym_3054 1 S') ≠ ∞ := ne_top_of_le_ne_top (aux_ne_lem_113 ho) (T.aux_le_lem_9646 S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (aux_sym_3844.aux_ne_lem_71 _ _) fin, ← r.M.aux_eq_lem_15046,
    aux_sym_3844.aux_eq_lem_7888 le_sup_right, ← r.fld_635 S hS ho S' hS' ho', r.fld_1942 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.fld_1942 _ hS' ho', aux_sym_332, aux_sym_332, add, ENNReal.toReal_add fin (aux_ne_lem_113 ho'), add_sub_cancel_right]
private theorem aux_eq_lem_10903 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.matrix_fld_8 (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem eq_of_matrix_lem_680 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (AuxStruct26.Sub.aux_decl_369 v V) = AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => AuxStruct26.Sub.aux_sym_139 (fun j => aux_sym_9362 K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.aux_eq_lem_10903⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.matrix_fld_28 (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := le_of_matrix_lem_27 (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.fld_635 _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.matrix_fld_8 _ _ (h i).1 (h i).2))⟩

private theorem aux_iff_lem_1203 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.aux_sym_3054 1 S' :=
  ⟨fun h => T.strict ((r.aux_eq_lem_11286 hS ho hS' ho').symm.trans (r.M.aux_sym_7315 h)),
    fun h => (r.ρ.monotone h).trans (r.fld_821 S' hS' ho').le⟩

section AuxStruct247
variable {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem aux_le_lem_10360 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.aux_sym_85 g hS aux_mem_lem_2553).2 ho).trans (a.o g ι).le
private theorem aux_eq_lem_10929 : a.app g (low T ι) = low T ι := by rw [a.aux_sym_9569 g 1 _ aux_mem_lem_2553, a.o]
private theorem aux_eq_lem_4864 (hS : S ∈ T.C ι) : a.app g (T.aux_sym_3054 1 S) = T.aux_sym_3054 1 (a.app g S) := by
  rw [aux_sym_3054, a.sup g S hS _ aux_mem_lem_1745, aux_eq_lem_10929, aux_sym_3054]
private theorem aux_eq_lem_1772 (hS : S ∈ T.C ι) : T.aux_sym_332 (a.app g S) = T.aux_sym_332 S := by
  rw [aux_sym_332, aux_sym_332, ← a.rel g S hS _ aux_mem_lem_1745, aux_eq_lem_10929]

private theorem aux_le_lem_5861 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.aux_iff_lem_1203 (a.mem g S hS) (aux_le_lem_10360 a g hS ho) (a.mem g S' hS') (aux_le_lem_10360 a g hS' ho'), ← aux_eq_lem_4864 a g hS',
    a.aux_sym_85 g hS (aux_mem_lem_1058 hS')]
  exact (r.aux_iff_lem_1203 hS ho hS' ho').1 h

private def aux_decl_44 (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem aux_eq_lem_9840 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.aux_decl_44 a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.aux_le_lem_5861 a g hS' ho' hS ho e.le) (r.aux_le_lem_5861 a g hS ho hS' ho' e.ge)

private theorem aux_eq_lem_132 : r.aux_decl_44 a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.aux_eq_lem_8404, r.aux_eq_lem_9840 a g aux_mem_lem_2553 le_rfl, a.o]
private theorem aux_eq_lem_47 : r.aux_decl_44 a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.aux_eq_lem_10903, r.aux_eq_lem_9840 a g (T.bot_mem' ι) bot_le, a.aux_decl_417]
private theorem aux_eq_lem_281 (X Y : r.M.Sub ι) : r.aux_decl_44 a g (X ⊔ Y) = r.aux_decl_44 a g X ⊔ r.aux_decl_44 a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.fld_635 S hS ho S' hS' ho', r.aux_eq_lem_9840 a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.aux_eq_lem_9840 a g hS ho,
    r.aux_eq_lem_9840 a g hS' ho', a.sup g S hS S' hS',
    r.fld_635 _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho) _ (a.mem g S' hS') (aux_le_lem_10360 a g hS' ho')]
private theorem eq_of_matrix_lem_3 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.aux_decl_44 a g (X.map (aux_sym_9362 K t)) = (r.aux_decl_44 a g X).map (aux_sym_9362 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrix_fld_8 t S hS ho, r.aux_eq_lem_9840 a g (T.matrix_fld_28 t S hS) (le_of_matrix_lem_27 t ho), r.aux_eq_lem_9840 a g hS ho, a.map g t S hS,
    r.matrix_fld_8 t _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho)]
private theorem eq_of_matrix_lem_147 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.aux_decl_44 a g (X ⊓ Y.aux_sym_254 (aux_sym_9362 K t)) = r.aux_decl_44 a g X ⊓ (r.aux_decl_44 a g Y).aux_sym_254 (aux_sym_9362 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrix_fld_7 t S hS ho B hB ho',
    r.aux_eq_lem_9840 a g (T.aux_sym_1331 t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB)) (inf_le_of_left_le (aux_lem_28334 ho)), r.aux_eq_lem_9840 a g hS ho,
    r.aux_eq_lem_9840 a g hB ho', a.aux_sym_1331 g t _ (aux_mem_lem_1058 hS) _ (aux_mem_lem_1058 hB), aux_eq_lem_4864 a g hS, aux_eq_lem_4864 a g hB,
    r.matrix_fld_7 t _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho) _ (a.mem g B hB) (aux_le_lem_10360 a g hB ho')]
private theorem aux_eq_lem_215 (X Y : r.M.Sub ι) : r.aux_decl_44 a g (X ⊓ Y) = r.aux_decl_44 a g X ⊓ r.aux_decl_44 a g Y := by
  classical
  simpa using r.eq_of_matrix_lem_147 a g (1 : Matrix ι ι ℤ) X Y
private theorem eq_of_matrix_lem_883 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.aux_decl_44 a g (Y.aux_sym_254 (aux_sym_9362 K t)) = (r.aux_decl_44 a g Y).aux_sym_254 (aux_sym_9362 K t) := by
  simpa only [top_inf_eq, aux_eq_lem_132] using r.eq_of_matrix_lem_147 a g t ⊤ Y
end AuxStruct247

theorem aux_lem_23046 (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) :
    ∃ b : AuxStruct26.AuxStruct247 Γ r.M.toAuxStruct26,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), aux_sym_3844.aux_sym_6360 (M := r.M) ((b.hom g).app ι B) = aux_sym_3844.aux_sym_6360 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', aux_sym_9362 K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.aux_decl_44 a g, r.aux_eq_lem_281 a g⟩, r.aux_eq_lem_215 a g⟩, r.aux_eq_lem_132 a g, r.aux_eq_lem_47 a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.aux_eq_lem_9840 a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.eq_of_matrix_lem_3 a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.eq_of_matrix_lem_883 a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.aux_eq_lem_9840 a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.aux_decl_44 a (g * h) _ = r.aux_decl_44 a g (r.aux_decl_44 a h _)
    rw [r.aux_eq_lem_9840 a _ hS ho, r.aux_eq_lem_9840 a h hS ho, r.aux_eq_lem_9840 a g (a.mem h S hS) (aux_le_lem_10360 a h hS ho), a.mul g h S hS]
  · change aux_sym_3844.aux_sym_6360 (r.aux_decl_44 a g _) = _
    rw [r.aux_eq_lem_9840 a g hS ho, r.fld_1942 _ (a.mem g S hS) (aux_le_lem_10360 a g hS ho), r.fld_1942 S hS ho, aux_eq_lem_1772 a g hS]
end aux_sym_5890
end aux_sym_223

end aux_sym_4249
