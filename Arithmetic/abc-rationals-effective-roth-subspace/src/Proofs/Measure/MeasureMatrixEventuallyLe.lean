module

public import Proofs.Measure.MeasureMatrixTendstoIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239}

theorem eventually_filter_le_lem_85 (l l' : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem matrix_eventually_exists_lem (l l' : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_filter_lt_lem_2] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem matrix_eventually_exists_lem_2 (l l' : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def aux_decl_306 (l l' : AuxNs2098 A σ) : AuxNs2098 A σ :=
  aux_decl_157 (fun J => aux_decl_764 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => aux_lem_33532 (l.word J) (l'.word J)) (eventually_filter_le_lem_85 l l') (matrix_eventually_exists_lem l l')

def matrixDef_232 (l l' : AuxNs2098 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  aux_decl_764 (l.S J) (l'.S J) ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem aux_iff_lem_629 {l l' : AuxNs2098 A σ} {J : ℕ} {x} : x ∈ (matrixDef_232 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      aux_sym_4249.aux_sym_47 A.M.W (l.t J) (x ∘ .inl) + aux_sym_4249.aux_sym_47 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [matrixDef_232, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, aux_sym_573]
  rfl

theorem aux_lem_4226 (l l' : AuxNs2098 A σ) (J : ℕ) : A.AuxNs457 (matrixDef_232 l l' J) :=
  aux_lem_2807 (aux_lem_33532 (l.word J) (l'.word J)) (of_matrix_lem_107 _ aux_sym_9692)

def aux_decl_243 (l l' : AuxNs2098 A σ) : AuxNs2098 A σ :=
  aux_decl_157 (matrixDef_232 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (aux_lem_4226 l l') (eventually_filter_le_lem_85 l l') (matrix_eventually_exists_lem_2 l l')

theorem aux_le_lem_6672 (l l' : AuxNs2098 A σ) : l ≤ aux_decl_306 l l' :=
  aux_iff_lem_1597.2 ⟨_, (aux_lem_11020 fun _ => id).matrix_lem aux_lem_170, .of_forall fun J x hx => by
    rw [aux_sym_7577, aux_eq_lem_8387, aux_sym_2933, aux_sym_573]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem aux_le_lem_7258 (l l' : AuxNs2098 A σ) : l' ≤ aux_decl_306 l l' :=
  aux_iff_lem_1597.2 ⟨_, aux_lem_170.matrix_lem (aux_lem_11020 fun _ => id), .of_forall fun J x hx => by
    rw [aux_sym_7577, aux_eq_lem_8387, aux_sym_2933, aux_sym_573]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem aux_le_lem_6370 (l l' : AuxNs2098 A σ) : aux_decl_243 l l' ≤ l :=
  aux_iff_lem_893.2 ⟨_, (aux_lem_11020 fun _ => .inl).aux_sym_191, .of_forall fun J x hx => by
    rw [aux_sym_7709, aux_eq_lem_8387, aux_sym_573, aux_sym_2933, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (aux_iff_lem_629.1 hx).1.1, eq_neg_of_add_eq_zero_right (aux_iff_lem_629.1 hx).2⟩⟩

theorem aux_le_lem_7253 (l l' : AuxNs2098 A σ) : aux_decl_243 l l' ≤ l' :=
  aux_iff_lem_893.2 ⟨_, aux_lem_11020 fun _ => .inr, .of_forall fun J x hx => by
    rw [aux_eq_lem_8387, aux_sym_573, aux_sym_2933, zero_add]
    exact ⟨(aux_iff_lem_629.1 hx).1.2, rfl⟩⟩

theorem AuxNs6333.mono {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (le : l ≤ l') : l'.AuxNs6333 :=
  h.imp fun _ hφ => hφ.trans le

theorem aux_lem_23278 : (o : AuxNs2098 A σ).AuxNs6333 := ⟨0, by rw [neg_zero]; exact aux_sym_9410 o⟩

theorem aux_le_lem_8669 (l : AuxNs2098 A σ) {ϑ h_step_43419 : ℝ} (h : ϑ ≤ h_step_43419) : aux_sym_76 ϑ l ≤ aux_sym_76 h_step_43419 l :=
  (aux_sym_9354 (h_step_43419 - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (aux_sym_9039 ϑ (h_step_43419 - ϑ) l).1)

theorem AuxNs6333.aux_decl_243 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) : (aux_decl_243 l l').AuxNs6333 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := aux_iff_lem_62.1 ((aux_le_lem_8669 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := aux_iff_lem_62.1 ((aux_le_lem_8669 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', aux_iff_lem_457.2 ⟨_, hg.aux_sym_191.matrix_lem hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [aux_sym_7577, aux_sym_7709, aux_iff_lem_629, aux_sym_573, aux_sym_2933, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem matrix_lem_103 (d : AuxNs273 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.matrixLogDef_4 S t + d.matrixLogDef_4 S' t' - d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have aux_sym_2493 : ∀ x, aux_sym_4249.aux_sym_47 A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [aux_sym_573, aux_sym_2933, aux_sym_324, zero_add]
  have wK : A.AuxNs457 K := aux_lem_2807 (aux_lem_33532 hS hS') (of_matrix_lem_107 _ aux_sym_9692)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have aux_sym_1139 : (K.map pr : A.M.Sub ι') = S' := by
    refine AuxStruct26.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, aux_sym_2493]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -aux_sym_4249.aux_sym_47 A.M.W t' y ∈ (S.map t).1 := ht ▸ AuxStruct26.Sub.aux_lem_554 _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_334.2 ?_)⟩, aux_sym_2493 _⟩
      rw [aux_sym_573]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ AuxStruct26.Sub.aux_sym_254 (t' * pr) ⊥ = aux_decl_764 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) (S' ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥) := by
    refine AuxStruct26.Sub.ext fun x => ?_
    simp only [hK, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, aux_sym_573, aux_sym_10662, aux_sym_2493]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.AuxNs457 X → A.AuxNs457 X' → d.matrixLogDef_4 (aux_decl_764 X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matrix_eq_lem_133 hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.eq_zero_of_matrix_lem_27 hX (by simp), d.eq_zero_of_matrix_lem_27 (aux_lem_33532 hX hX') (by simp),
      AuxStruct26.Sub.matrix_eq_lem, inf_top_eq] at this
    linarith
  have h₁ := d.matrix_eq_lem_133 hS hS' t t' (ht ▸ le_top)
  have h₂ := d.eq_of_matrix_lem_872 wK t' pr
  rw [ker, zero (aux_lem_2807 hS (of_matrix_lem_107 _ aux_sym_9692)) (aux_lem_2807 hS' (of_matrix_lem_107 _ aux_sym_9692)), aux_sym_1139, mul] at h₂
  linarith

variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem aux_eq_lem_4849 (l l' : AuxNs2098 A σ) : R.U (aux_decl_306 l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (aux_decl_306 l l') := sup_le (R.mono (aux_le_lem_6672 l l')) (R.mono (aux_le_lem_7258 l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (aux_sym_223.aux_le_lem_7928 (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.aux_sym_3054 φ (R.U (aux_decl_306 l l'))) ?_)
  have aux_sym_10069 : _ = R.C.toAuxStruct262.aux_sym_10069 (R.C.aux_sym_3054 φ (R.U (aux_decl_306 l l'))) :=
    tendsto_nhds_unique (matrix_tendsto_lem_3 R φ l l') (matrix_tendsto_lem_2 R φ)
  exact congrArg Subtype.val (AuxStruct315.aux_eq_lem_1841 (L := R.C.L Unit)
    (a := ⟨_, R.C.fld_2495 φ _ mem⟩) (b := ⟨_, R.C.fld_2495 φ _ (R.mem _)⟩) (sup_le_sup_right le _) aux_sym_10069.ge)

theorem aux_eq_lem_13985 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) : R.U (aux_decl_243 l l') = R.U l ⊓ R.U l' := by
  have le : R.U (aux_decl_243 l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (aux_le_lem_6370 l l')) (R.mono (aux_le_lem_7253 l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, h_step_55609⟩ := (h.mono (aux_le_lem_6672 l l')).U R
  obtain ⟨h_step_43271, -, aux_sym_7653⟩ := (h.aux_decl_243 h').U R
  have aux_sym_10069 := tendsto_nhds_unique aux_sym_7653 (((lim.add lim').sub h_step_55609).congr' ?_)
  · have aux_sym_4634 := AuxStruct262.aux_eq_lem_6610 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [aux_eq_lem_4849] at aux_sym_10069
    refine congrArg Subtype.val (AuxStruct315.aux_eq_lem_1841 (L := R.C.L Unit)
      (a := ⟨_, h_step_43271⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' aux_sym_4634).le.trans aux_sym_10069.ge
  · filter_upwards [h.eventually_filter_eq_lem_33] with J aux_sym_5952
    rw [aux_decl_243, aux_decl_306, aux_lem_8229, aux_lem_8229, matrixDef_232, matrix_lem_103 d (l.word J) (l'.word J) _ aux_sym_5952, sub_div, add_div]

theorem aux_le_lem_6549 (g : ℕ → aux_sym_4202 aux_sym_247) {l l' : AuxNs2098 A σ} (h : l ≤ l') : aux_sym_192 g l ≤ aux_sym_192 g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J aux_sym_5952 => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).aux_sym_2216 _ _).ge.trans ((A.act.hom (g J)).mono aux_sym_5952.1)
  · refine ((A.act.hom (g J)).mono aux_sym_5952.2).trans_eq ?_
    rw [AuxStruct26.Hom.matrix_fld_24, AuxStruct26.Hom.aux_sym_7875]
    rfl

theorem aux_lem_5827 (g : ℕ → aux_sym_4202 aux_sym_247) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) :
    (aux_sym_192 g (aux_sym_60 S h) : AuxNs2098 A σ) = aux_sym_60 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => aux_lem_15512 _ (h J) := by
  simp only [aux_sym_192, aux_sym_60, aux_decl_157]
  congr
  exact funext fun J => (A.act.hom (g J)).aux_sym_2216 _ _

theorem aux_sym_4827 (g : ℕ → aux_sym_4202 aux_sym_247) : (aux_sym_192 g o : AuxNs2098 A σ) = o := by
  rw [o, aux_lem_5827]
  simp only [AuxStruct26.Hom.aux_eq_lem_15408]

end AuxNs2098
end aux_sym_4249
