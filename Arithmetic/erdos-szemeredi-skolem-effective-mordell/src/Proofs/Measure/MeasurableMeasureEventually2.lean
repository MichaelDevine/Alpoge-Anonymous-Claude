module

public import Proofs.Measure.MeasurableMeasureZmod7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs811
open AuxNs6363 AuxNs594

variable {R : AuxNs6363} {σ : Type} [Fintype σ] [DecidableEq σ]

def auxDef_706 (Q : ℕ → ℕ) (T X : auxDef_6683) : auxDef_6683 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem aux_lem_24498 (Q : ℕ → ℕ) {T X : auxDef_6683} (h_step_48776 : ∀ i, Loc (T i)) (aux_sym_7812 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (auxDef_706 Q T X i) :=
  ((h_step_48776 i).aux_sym_352 (aux_sym_7812 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem aux_lem_4530 (Q : ℕ → ℕ) (T X : auxDef_6683) (i ω) : X i ω ≡ auxDef_706 Q T X i ω [ZMOD Q i] := by
  simp [auxDef_706, Int.ModEq]

theorem aux_lem_29815 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X₂ X) (T : auxDef_6683) : R.aux_decl_141 Q X₂ (auxDef_706 Q T X) :=
  AuxNs803.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (aux_lem_4530 Q T X i ω))

theorem aux_lem_14598 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X₂ X) (T : auxDef_6683) :
    R.AuxNs2649 (auxDef_706 Q T X₂) (auxDef_706 Q T X) :=
  AuxNs803.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem aux_lem_30720 (Q : ℕ → ℕ) (X : auxDef_6683) : R.aux_decl_141 Q X X := by
  simpa [aux_decl_141] using aux_lem_31535

theorem aux_lem_413 {Q : ℕ → ℕ} {X X₂ : auxDef_6683} (h : R.aux_decl_141 Q X X₂) : R.aux_decl_141 Q X₂ X :=
  AuxNs803.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem aux_lem_1299 {Q : ℕ → ℕ} {X Y Z : auxDef_6683} (h : R.aux_decl_141 Q X Y) (h' : R.aux_decl_141 Q Y Z) : R.aux_decl_141 Q X Z := by
  refine (AuxNs803.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem of_measurable_lem_42 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : aux_sym_1797 → ℤ} {g : aux_sym_1797 → ι → ℤ} {g' : aux_sym_1797 → γ}
    (h : IndepFun f g aux_sym_7730) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' aux_sym_7730 := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem of_eventually_filter_lem_22 {τ : Type} [Fintype τ] {X T : auxDef_6683} {x} {V : τ → auxDef_6683} (hX : R.AuxNs131 X x) (hT : R.AuxNs131 T x)
    (l : ∀ β i, Loc (V β i)) (h_step_5023 : R.AuxNs1655 X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) aux_sym_7730)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.AuxNs131 (auxDef_706 Q T X) x ∧ R.AuxNs1655 (auxDef_706 Q T X) V := by
  have h_step_48776 : ∀ i, Loc (T i) := hT.1 ()
  have aux_sym_7812 : ∀ i, Loc (X i) := hX.1 ()
  have hj : AuxNs4045 R X x V := aux_lem_19568 hX h_step_5023
  have hn := exp_of_eventually_filter_lem (hQ.mono fun _ h => h.2)
  exact of_eventually_filter_lem_4 (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (h_step_48776 i).comp (· / (Q i : ℤ))) (fun i => (aux_sym_7812 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (AuxNs803.mono' ((hT.aux_lem_16369.add hn).add (AuxNs803.add hj hn)) (Eventually.of_forall fun _ => le_of_measure_lem_10 _ _)
      (hQ.mono fun i hQ => exp_prod_le_lem (h_step_48776 i) (aux_sym_7812 i) (aux_sym_1256.Loc.aux_decl_151 fun β => l β i) (x i) hQ.1 (hi i)))

theorem aux_lem_19285 {A : σ → auxDef_6683} {z} (h : R.AuxNs212 A z) (α : σ) {X : auxDef_6683} (hX : R.AuxNs131 X (z α))
    (hi : R.AuxNs1655 X fun β : {β // β ≠ α} => A β) : R.AuxNs212 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem of_eventually_filter_lem_29 {A : σ → auxDef_6683} {z} (h : R.AuxNs212 A z) (α : σ) {T : auxDef_6683} (hT : R.AuxNs131 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) aux_sym_7730) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.AuxNs212 (Function.update A α (auxDef_706 Q T (A α))) z := by
  have h₃ := of_eventually_filter_lem_22 (V := fun β : {β // β ≠ α} => A β) (h.aux_sym_10048 α) hT (fun β => h.1 β)
    (h.aux_lem_13556 α Subtype.val fun β => β.2)
    (fun i => of_measurable_lem_42 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact aux_lem_19285 h α h₃.1 h₃.2

theorem aux_lem_30165 {A : σ → auxDef_6683} {z} {α : σ} {X X' : auxDef_6683} (h : R.AuxNs212 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.AuxNs2649 X X') : R.AuxNs212 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.aux_lem_19118 l' (aux_lem_31016 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact AuxNs2649.aux_sym_169 _

omit [Fintype σ] in
theorem eq_of_finset_lem_446 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → auxDef_6683) (X : auxDef_6683) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem subset_of_eventually_filter_lem_2 {A C : σ → auxDef_6683} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.AuxNs212 (s.piecewise C A) z) {T : auxDef_6683} (hT : R.AuxNs131 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) aux_sym_7730) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : auxDef_6683} (aux_sym_7812 : ∀ i, Loc (X i))
    (hX : R.aux_decl_141 Q (A α) X) :
    ∀ s ⊆ insert α t, R.AuxNs212 (s.piecewise (Function.update C α (auxDef_706 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases h_step_42465 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) aux_sym_7730 := fun i => by
      refine of_measurable_lem_42 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := of_eventually_filter_lem_29 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase h_step_42465, Finset.piecewise_insert, Function.update_self, eq_of_finset_lem_446 out]
    exact aux_lem_30165 one (aux_lem_24498 Q (hT.1 ()) aux_sym_7812) (aux_lem_14598 hX T)
  · rw [eq_of_finset_lem_446 h_step_42465]
    exact h s (Finset.erase_eq_of_notMem h_step_42465 ▸ hs')

theorem subset_of_eventually_filter_lem {Z Z₂ : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (h₂ : R.AuxNs212 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.aux_decl_141 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → auxDef_6683, (∀ α i, Loc (C α i)) ∧ (∀ α, R.aux_decl_141 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.AuxNs212 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.AuxNs212 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => aux_lem_30720 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, h_step_748, aux_sym_6769, aux_sym_5944, h_step_20845⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [h_step_748 β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := aux_sym_2695 l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) aux_sym_7730 :=
      fun e i => of_measurable_lem_42 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (auxDef_706 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      subset_of_eventually_filter_lem_2 aux_sym_5944 hT (ind .inl) (hQ α) (h.1 α) (aux_lem_30720 _ _),
      subset_of_eventually_filter_lem_2 h_step_20845 hT (ind .inr) (hQ α) (h.1 α) (aux_lem_413 (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact aux_lem_24498 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact h_step_748 β
    · rw [hβ, Function.update_self]
      exact aux_lem_29815 (aux_lem_30720 _ _) T
    · rw [Function.update_of_ne hβ]
      exact aux_sym_6769 β

end aux_sym_4249.AuxNs1028.AuxNs811
