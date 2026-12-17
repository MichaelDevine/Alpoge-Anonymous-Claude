module

public import Proofs.Measure.MeasurableMeasureZmod38

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs811
open AuxNs6363 AuxNs594

variable {R : AuxNs6363} {σ : Type} [Fintype σ] [DecidableEq σ]

def auxDef_706 (Q : ℕ → ℕ) (T X : auxDef_6683) : auxDef_6683 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem aux_lem_24498 (Q : ℕ → ℕ) {T X : auxDef_6683} (h_step_48776 : ∀ i, Loc (T i)) (aux_sym_7812 : ∀ i, Loc (X i))
    (i : ℕ) : Loc (auxDef_706 Q T X i) :=
  ((h_step_48776 i).aux_sym_352 (aux_sym_7812 i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem aux_lem_4530 (Q : ℕ → ℕ) (T X : auxDef_6683) (i ω) :
    X i ω ≡ auxDef_706 Q T X i ω [ZMOD Q i] := by
  simp [auxDef_706, Int.ModEq]

theorem aux_lem_29815 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X₂ X) (T : auxDef_6683) :
    R.aux_decl_141 Q X₂ (auxDef_706 Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (aux_lem_4530 Q T X i ω)), (·.trans (aux_lem_4530 Q T X i ω).symm)⟩

theorem aux_lem_14598 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X₂ X) (T : auxDef_6683) :
    R.AuxNs2649 (auxDef_706 Q T X₂) (auxDef_706 Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [auxDef_706, e.eq]

theorem aux_lem_30720 (Q : ℕ → ℕ) (X : auxDef_6683) : R.aux_decl_141 Q X X :=
  R.aux_lem_31535.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem aux_lem_413 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X X₂) : R.aux_decl_141 Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem aux_lem_1299 {Q : ℕ → ℕ} {X Y Z : auxDef_6683} (h : R.aux_decl_141 Q X Y) (h' : R.aux_decl_141 Q Y Z) :
    R.aux_decl_141 Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem of_measurable_lem_42 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : aux_sym_1797 → ℤ}
    {g : aux_sym_1797 → ι → ℤ} {g' : aux_sym_1797 → γ} (h : IndepFun f g aux_sym_7730) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' aux_sym_7730 := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem of_eventually_filter_lem_22 {τ : Type} [Fintype τ] {X T : auxDef_6683} {x} {V : τ → auxDef_6683} (hX : R.AuxNs131 X x)
    (hT : R.AuxNs131 T x) (l : ∀ β i, Loc (V β i)) (h_step_5023 : R.AuxNs1655 X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) aux_sym_7730)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.AuxNs131 (auxDef_706 Q T X) x ∧ R.AuxNs1655 (auxDef_706 Q T X) V := by
  have hd := exp_of_eventually_filter_lem (R := R) (hQ.mono fun _ h => h.2)
  have h_step_48776 : ∀ i, Loc (T i) := hT.1 ()
  have aux_sym_7812 : ∀ i, Loc (X i) := hX.1 ()
  rw [show auxDef_706 Q T X = aux_sym_2745 Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [auxDef_706, Pi.add_apply, aux_eq_lem_15198, aux_sym_2745]]
  refine of_eventually_filter_lem_4 (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (h_step_48776 i).comp (· / (Q i : ℤ))) (fun i => (aux_sym_7812 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.aux_lem_16369.add hd).add ((aux_lem_19568 hX h_step_5023).add hd))).mono'
      (Eventually.of_forall fun _ => le_of_measure_lem_10 _ _) (hQ.mono fun i h => ?_))
  exact exp_prod_le_lem (h_step_48776 i) (aux_sym_7812 i) (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 fun β => l β i) (x i) h.1 (hi i)

theorem aux_lem_19285 {A : σ → auxDef_6683} {z} (h : R.AuxNs212 A z) (α : σ) {X : auxDef_6683}
    (hX : R.AuxNs131 X (z α)) (hi : R.AuxNs1655 X fun β : {β // β ≠ α} => A β) :
    R.AuxNs212 (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem of_eventually_filter_lem_29 {A : σ → auxDef_6683} {z} (h : R.AuxNs212 A z) (α : σ) {T : auxDef_6683}
    (hT : R.AuxNs131 T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) aux_sym_7730) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.AuxNs212 (Function.update A α (auxDef_706 Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := of_eventually_filter_lem_22 (h.aux_sym_10048 α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.aux_lem_13556 α Subtype.val fun β => β.2)
    (fun i => of_measurable_lem_42 (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact aux_lem_19285 h α hs hn

theorem aux_lem_30165 {A : σ → auxDef_6683} {z} {α : σ} {X X' : auxDef_6683}
    (h : R.AuxNs212 (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.AuxNs2649 X X') :
    R.AuxNs212 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.aux_lem_19118 l' (aux_lem_31016 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using AuxNs2649.aux_sym_169 (R := R) (A β)

omit [Fintype σ] in
theorem eq_of_finset_lem_446 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → auxDef_6683)
    (X : auxDef_6683) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem subset_of_eventually_filter_lem_2 {A C : σ → auxDef_6683} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.AuxNs212 (s.piecewise C A) z) {T : auxDef_6683} (hT : R.AuxNs131 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) aux_sym_7730) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : auxDef_6683}
    (aux_sym_7812 : ∀ i, Loc (X i)) (hX : R.aux_decl_141 Q (A α) X) :
    ∀ s ⊆ insert α t, R.AuxNs212 (s.piecewise (Function.update C α (auxDef_706 Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := of_eventually_filter_lem_29 (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => of_measurable_lem_42 (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert aux_lem_30165 hg (aux_lem_24498 Q (hT.1 ()) aux_sym_7812)
      (aux_lem_14598 (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [eq_of_finset_lem_446 hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem subset_of_eventually_filter_lem {Z Z₂ : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (h₂ : R.AuxNs212 Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.aux_decl_141 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → auxDef_6683, (∀ α i, Loc (C α i)) ∧ (∀ α, R.aux_decl_141 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.AuxNs212 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.AuxNs212 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => aux_lem_30720 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, h_step_748, aux_sym_6769, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := aux_sym_2695 (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [h_step_748 γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (auxDef_706 (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      subset_of_eventually_filter_lem_2 h₁ hT (fun i => of_measurable_lem_42 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (aux_lem_30720 _ _),
      subset_of_eventually_filter_lem_2 h₂' hT (fun i => of_measurable_lem_42 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (aux_lem_413 (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using aux_lem_24498 (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using h_step_748 β i
    · by_cases hb : β = α
      · subst hb; simpa using aux_lem_29815 (aux_lem_30720 (R := R) (Q β) (Z β)) T
      · simpa [hb] using aux_sym_6769 β

end aux_sym_4249.AuxNs1028.AuxNs811
