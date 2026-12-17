module

public import Proofs.Measure.MeasureMatrixTendstoIff2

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
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem matrix_eventually_exists_lem (l l' : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_filter_lt_lem_2] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem matrix_eventually_exists_lem_2 (l l' : AuxNs2098 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrixDef_16 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def aux_decl_306 (l l' : AuxNs2098 A σ) : AuxNs2098 A σ :=
  aux_decl_157 (fun J => aux_decl_764 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => aux_lem_33532 (l.word J) (l'.word J)) (eventually_filter_le_lem_85 l l') (matrix_eventually_exists_lem l l')

def matrixDef_232 (l l' : AuxNs2098 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  aux_decl_764 (l.S J) (l'.S J) ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem aux_iff_lem_629 {l l' : AuxNs2098 A σ} {J : ℕ} {x} : x ∈ (matrixDef_232 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      aux_sym_4249.aux_sym_47 A.M.W (l.t J) (x ∘ .inl) + aux_sym_4249.aux_sym_47 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [matrixDef_232, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, aux_sym_573]
  exact Iff.rfl
theorem aux_lem_4226 (l l' : AuxNs2098 A σ) (J : ℕ) : A.AuxNs457 (matrixDef_232 l l' J) := by
  exact aux_lem_2807 (aux_lem_33532 (l.word J) (l'.word J)) (of_matrix_lem_107 _ aux_sym_9692)
def aux_decl_243 (l l' : AuxNs2098 A σ) : AuxNs2098 A σ :=
  aux_decl_157 (matrixDef_232 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (aux_lem_4226 l l') (eventually_filter_le_lem_85 l l')
    (matrix_eventually_exists_lem_2 l l')

theorem aux_le_lem_6672 (l l' : AuxNs2098 A σ) : l ≤ aux_decl_306 l l' := by
  refine aux_iff_lem_1597.2 ⟨fun _ => Matrix.fromRows (aux_sym_10991 ℚ id) 0, (aux_lem_11020 _).matrix_lem aux_lem_170,
    .of_forall fun J x hx => ?_⟩
  rw [aux_sym_7577, aux_eq_lem_8387, aux_sym_2933]
  exact ⟨AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨hx, zero_mem _⟩, by simp [aux_sym_573]; exact map_zero _⟩
theorem aux_le_lem_7258 (l l' : AuxNs2098 A σ) : l' ≤ aux_decl_306 l l' := by
  refine aux_iff_lem_1597.2 ⟨fun _ => Matrix.fromRows 0 (aux_sym_10991 ℚ id), aux_lem_170.matrix_lem (aux_lem_11020 _),
    .of_forall fun J x hx => ?_⟩
  rw [aux_sym_7577, aux_eq_lem_8387, aux_sym_2933]
  exact ⟨AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨zero_mem _, hx⟩, by simp [aux_sym_573]; exact map_zero _⟩
theorem aux_le_lem_6370 (l l' : AuxNs2098 A σ) : aux_decl_243 l l' ≤ l := by
  refine aux_iff_lem_893.2 ⟨fun _ => -aux_sym_10991 ℚ Sum.inl, (aux_lem_11020 _).aux_sym_191, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := aux_iff_lem_629.1 hx
  rw [aux_sym_7709, aux_eq_lem_8387, aux_sym_573, aux_sym_2933, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem aux_le_lem_7253 (l l' : AuxNs2098 A σ) : aux_decl_243 l l' ≤ l' := by
  refine aux_iff_lem_893.2 ⟨fun _ => aux_sym_10991 ℚ Sum.inr, aux_lem_11020 _, .of_forall fun J x hx => ?_⟩
  rw [aux_eq_lem_8387, aux_sym_573, aux_sym_2933, zero_add]
  exact ⟨(aux_iff_lem_629.1 hx).1.2, rfl⟩

theorem AuxNs6333.mono {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (le : l ≤ l') : l'.AuxNs6333 := by
  exact h.imp fun _ hφ => hφ.trans le
theorem aux_lem_23278 : (o : AuxNs2098 A σ).AuxNs6333 := by
  exact ⟨0, by simpa using aux_sym_9410 o⟩
theorem aux_le_lem_8669 (l : AuxNs2098 A σ) {ϑ h_step_43419 : ℝ} (h : ϑ ≤ h_step_43419) : aux_sym_76 ϑ l ≤ aux_sym_76 h_step_43419 l := by
  simpa using (aux_sym_9354 _ (sub_nonneg.2 h) _).trans (aux_sym_9039 ϑ (h_step_43419 - ϑ) l).1
theorem AuxNs6333.aux_decl_243 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) : (aux_decl_243 l l').AuxNs6333 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := aux_iff_lem_62.1 ((aux_le_lem_8669 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', aux_sym_6025⟩ :=
    aux_iff_lem_62.1 ((aux_le_lem_8669 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', aux_iff_lem_457.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.aux_sym_191.matrix_lem hg', ?_⟩⟩
  filter_upwards [ev, aux_sym_6025] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [aux_sym_7577, aux_sym_7709]
  refine ⟨aux_iff_lem_629.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [aux_sym_573, aux_sym_2933, zero_add]
    exact v'

theorem matrix_lem_103 (d : AuxNs273 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.matrixLogDef_4 S t + d.matrixLogDef_4 S' t' - d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.matrix_eq_lem_133 hS hS' t t' (ht ▸ le_top)
  set K := aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥
  have p₂ := d.eq_of_matrix_lem_872 (S := K) (aux_lem_2807 (aux_lem_33532 hS hS') (of_matrix_lem_107 _ aux_sym_9692)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [aux_sym_573, aux_sym_2933, zero_add, aux_sym_324]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := AuxStruct26.Sub.aux_sym_206.1 (ht ▸ AuxStruct26.Sub.aux_lem_554 (-aux_sym_4249.aux_sym_47 A.M.W t' y))
      refine AuxStruct26.Sub.aux_sym_206.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_334.2 ?_)⟩, by simp [aux_sym_573]⟩
      rw [aux_sym_573]
      simp [hz']
  have e₃ : K ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols 0 t') ⊥ =
      aux_decl_764 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) (S' ⊓ AuxStruct26.Sub.aux_sym_254 t' ⊥) :=
    AuxStruct26.Sub.aux_eq_lem_16641 fun x => by
      simp only [K, AuxStruct26.Sub.aux_iff_lem_49, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334,
        aux_sym_573, aux_sym_2933, zero_add]
      aesop
  have aux_sym_7842 : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => AuxStruct26.Sub.iff_of_matrix_lem_2.2 (by rw [AuxStruct26.Sub.matrix_eq_lem]; exact le_top)
  have k₁ := aux_lem_2807 hS (of_matrix_lem_107 t aux_sym_9692)
  have k₂ := aux_lem_2807 hS' (of_matrix_lem_107 t' aux_sym_9692)
  have p₃ := d.matrix_eq_lem_133 k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((aux_sym_7842 _).trans bot_le)
  rw [Matrix.fromCols_zero, d.eq_zero_of_matrix_lem_27 (aux_lem_33532 k₁ k₂) (le_bot_iff.1 (aux_sym_7842 _)),
    d.eq_zero_of_matrix_lem_27 k₁ (le_bot_iff.1 (aux_sym_7842 _)), AuxStruct26.Sub.matrix_eq_lem, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem aux_eq_lem_15479 {T : aux_sym_223} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toAuxStruct262.aux_sym_10069 S = T.toAuxStruct262.aux_sym_10069 S') : S = S' := by
  by_contra ne
  exact (T.toAuxStruct262.aux_lem_13520 Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem aux_eq_lem_4849 (l l' : AuxNs2098 A σ) : R.U (aux_decl_306 l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (aux_le_lem_6672 l l')) (R.mono (aux_le_lem_7258 l l'))
  refine le_antisymm (aux_sym_223.aux_le_lem_7928 (R.mem _) hX fun φ => le_sup_left.trans
    (aux_eq_lem_15479 (R.C.fld_2495 φ _ hX) (R.C.fld_2495 φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (matrix_tendsto_lem_3 R φ l l') (matrix_tendsto_lem_2 R φ))).ge) le
theorem aux_eq_lem_13985 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) :
    R.U (aux_decl_243 l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.aux_decl_243 h').U R
  obtain ⟨-, -, h_step_5194⟩ := (h.mono (aux_le_lem_6672 l l')).U R
  rw [aux_eq_lem_4849 R] at h_step_5194
  have aux_sym_8077 := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (aux_lem_8229 d J))
    (((v₁.add v₂).sub (h_step_5194.congr fun J => congrArg (· / σ.u J) (aux_lem_8229 d J))).congr' (by
      filter_upwards [h.eventually_filter_eq_lem_33] with J aux_sym_5952
      rw [matrixDef_232, matrix_lem_103 d (l.word J) (l'.word J) (l'.t J) aux_sym_5952]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := AuxStruct262.aux_eq_lem_6610 (N := R.C.toAuxStruct262) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact aux_eq_lem_15479 L₃ hI (le_inf (R.mono (aux_le_lem_6370 l l')) (R.mono (aux_le_lem_7253 l l')))
    (by linarith)

theorem aux_le_lem_6549 (g : ℕ → aux_sym_4202 aux_sym_247) {l l' : AuxNs2098 A σ} (h : l ≤ l') : aux_sym_192 g l ≤ aux_sym_192 g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J aux_sym_5952 => ⟨?_, ?_⟩⟩ : Le (aux_sym_192 g l) (aux_sym_192 g l'))
  · exact ((A.act.hom (g J)).aux_sym_2216 _ _).symm.le.trans ((A.act.hom (g J)).mono aux_sym_5952.1)
  · exact ((A.act.hom (g J)).mono aux_sym_5952.2).trans_eq
      (((A.act.hom (g J)).matrix_fld_24 _ _).trans (congrArg _ (A.act.hom (g J)).aux_sym_7875))
theorem aux_lem_5827 (g : ℕ → aux_sym_4202 aux_sym_247) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) :
    (aux_sym_192 g (aux_sym_60 S h) : AuxNs2098 A σ) =
      aux_sym_60 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => aux_lem_15512 _ (h J) := by
  simp only [aux_sym_192, aux_sym_60, aux_decl_157]
  congr
  exact funext fun J => (A.act.hom (g J)).aux_sym_2216 _ _
theorem aux_sym_4827 (g : ℕ → aux_sym_4202 aux_sym_247) : (aux_sym_192 g o : AuxNs2098 A σ) = o := by
  exact (aux_lem_5827 g _).trans (by simp only [AuxStruct26.Hom.aux_eq_lem_15408]; rfl)
end AuxNs2098
end aux_sym_4249
