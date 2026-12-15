module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs182
open ConvexMeasureNs2052 ConvexMeasureIndexNs

variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] [DecidableEq σ]

def IsConvexMeasureEqPred10 (Q : ℕ → ℕ) (T X : convexMeasureDef_416) : convexMeasureDef_416 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem convex_measure_prop_lem_1296 (Q : ℕ → ℕ) {T X : convexMeasureDef_416} (h_le_hyp_13528 : ∀ i, Loc (T i)) (val_fld_4726 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (IsConvexMeasureEqPred10 Q T X i) :=
  ((h_le_hyp_13528 i).mvpoly_poly_eq_lem_28 (val_fld_4726 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem convex_measure_eq_lem_1092 (Q : ℕ → ℕ) (T X : convexMeasureDef_416) (i ω) : X i ω ≡ IsConvexMeasureEqPred10 Q T X i ω [ZMOD Q i] := by
  simp [IsConvexMeasureEqPred10, Int.ModEq]

theorem convex_measure_eq_lem_6882 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X₂ X) (T : convexMeasureDef_416) : R.IsAbsEqPred2 Q X₂ (IsConvexMeasureEqPred10 Q T X) :=
  ConvexMeasureNs178.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (convex_measure_eq_lem_1092 Q T X i ω))

theorem convex_measure_prop_lem_800 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X₂ X) (T : convexMeasureDef_416) :
    R.ConvexMeasureNs834 (IsConvexMeasureEqPred10 Q T X₂) (IsConvexMeasureEqPred10 Q T X) :=
  ConvexMeasureNs178.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem witt_subspace_eq_lem_3302 (Q : ℕ → ℕ) (X : convexMeasureDef_416) : R.IsAbsEqPred2 Q X X := by
  simpa [IsAbsEqPred2] using convex_measure_eq_lem_7270

theorem witt_subspace_eq_lem_34 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X X₂) : R.IsAbsEqPred2 Q X₂ X :=
  ConvexMeasureNs178.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem core_arithmetic_prop_of_prime_lem_2 {Q : ℕ → ℕ} {X Y Z : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X Y) (h' : R.IsAbsEqPred2 Q Y Z) : R.IsAbsEqPred2 Q X Z := by
  refine (ConvexMeasureNs178.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem convex_measure_prop_of_measurable_lem_104 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : towerBound → ℤ} {g : towerBound → ι → ℤ} {g' : towerBound → γ}
    (h : IndepFun f g CoreArithmeticInjNs2) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' CoreArithmeticInjNs2 := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem convex_measure_prop_of_exp_lem_10 {τ : Type} [Fintype τ] {X T : convexMeasureDef_416} {x} {V : τ → convexMeasureDef_416} (hX : R.ConvexMeasureNs40 X x) (hT : R.ConvexMeasureNs40 T x)
    (l : ∀ β i, Loc (V β i)) (h_step_hyp_5732 : R.ConvexMeasureNs492 X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) CoreArithmeticInjNs2)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.ConvexMeasureNs40 (IsConvexMeasureEqPred10 Q T X) x ∧ R.ConvexMeasureNs492 (IsConvexMeasureEqPred10 Q T X) V := by
  have h_le_hyp_13528 : ∀ i, Loc (T i) := hT.1 ()
  have val_fld_4726 : ∀ i, Loc (X i) := hX.1 ()
  have hj : ConvexMeasureIndexNs2 R X x V := convex_measure_eq_lem_4398 hX h_step_hyp_5732
  have hn := exp_eq_lem_38 (hQ.mono fun _ h => h.2)
  exact convex_measure_prop_of_log_exp_lem (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (h_le_hyp_13528 i).comp (· / (Q i : ℤ))) (fun i => (val_fld_4726 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (ConvexMeasureNs178.mono' ((hT.convex_measure_eq_lem_3676.add hn).add (ConvexMeasureNs178.add hj hn)) (Eventually.of_forall fun _ => convex_measure_le_lem_3812 _ _)
      (hQ.mono fun i hQ => exp_le_lem_70 (h_le_hyp_13528 i) (val_fld_4726 i) (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i) (x i) hQ.1 (hi i)))

theorem convex_measure_prop_lem_1006 {A : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 A z) (α : σ) {X : convexMeasureDef_416} (hX : R.ConvexMeasureNs40 X (z α))
    (hi : R.ConvexMeasureNs492 X fun β : {β // β ≠ α} => A β) : R.ConvexMeasureNs52 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem convex_measure_prop_of_exp_lem_16 {A : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 A z) (α : σ) {T : convexMeasureDef_416} (hT : R.ConvexMeasureNs40 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) CoreArithmeticInjNs2) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.ConvexMeasureNs52 (Function.update A α (IsConvexMeasureEqPred10 Q T (A α))) z := by
  have h₃ := convex_measure_prop_of_exp_lem_10 (V := fun β : {β // β ≠ α} => A β) (h.core_arithmetic_prop_lem_3572 α) hT (fun β => h.1 β)
    (h.convex_measure_prop_lem_722 α Subtype.val fun β => β.2)
    (fun i => convex_measure_prop_of_measurable_lem_104 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact convex_measure_prop_lem_1006 h α h₃.1 h₃.2

theorem convex_measure_prop_lem_1664 {A : σ → convexMeasureDef_416} {z} {α : σ} {X X' : convexMeasureDef_416} (h : R.ConvexMeasureNs52 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.ConvexMeasureNs834 X X') : R.ConvexMeasureNs52 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.convex_measure_prop_lem_990 l' (convex_measure_prop_lem_1696 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact ConvexMeasureNs834.core_arithmetic_eq_lem_114 _

omit [Fintype σ] in
theorem convex_measure_eq_lem_7668 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → convexMeasureDef_416) (X : convexMeasureDef_416) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

theorem convex_measure_subset_of_exp_lem_2 {A C : σ → convexMeasureDef_416} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C A) z) {T : convexMeasureDef_416} (hT : R.ConvexMeasureNs40 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) CoreArithmeticInjNs2) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : convexMeasureDef_416} (val_fld_4726 : ∀ i, Loc (X i))
    (hX : R.IsAbsEqPred2 Q (A α) X) :
    ∀ s ⊆ insert α t, R.ConvexMeasureNs52 (s.piecewise (Function.update C α (IsConvexMeasureEqPred10 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases h_step_hyp_48000 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) CoreArithmeticInjNs2 := fun i => by
      refine convex_measure_prop_of_measurable_lem_104 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := convex_measure_prop_of_exp_lem_16 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase h_step_hyp_48000, Finset.piecewise_insert, Function.update_self, convex_measure_eq_lem_7668 out]
    exact convex_measure_prop_lem_1664 one (convex_measure_prop_lem_1296 Q (hT.1 ()) val_fld_4726) (convex_measure_prop_lem_800 hX T)
  · rw [convex_measure_eq_lem_7668 h_step_hyp_48000]
    exact h s (Finset.erase_eq_of_notMem h_step_hyp_48000 ▸ hs')

theorem convex_measure_subset_of_exp_lem {Z Z₂ : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (h₂ : R.ConvexMeasureNs52 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.IsAbsEqPred2 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → convexMeasureDef_416, (∀ α i, Loc (C α i)) ∧ (∀ α, R.IsAbsEqPred2 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => witt_subspace_eq_lem_3302 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, h_step_hyp_906, mvpoly_poly_coeff_le_lem_92, IsConvexMeasureExistsPred82, h_step_hyp_23534⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [h_step_hyp_906 β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := core_arithmetic_eq_lem_5888 l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) CoreArithmeticInjNs2 :=
      fun e i => convex_measure_prop_of_measurable_lem_104 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (IsConvexMeasureEqPred10 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      convex_measure_subset_of_exp_lem_2 IsConvexMeasureExistsPred82 hT (ind .inl) (hQ α) (h.1 α) (witt_subspace_eq_lem_3302 _ _),
      convex_measure_subset_of_exp_lem_2 h_step_hyp_23534 hT (ind .inr) (hQ α) (h.1 α) (witt_subspace_eq_lem_34 (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact convex_measure_prop_lem_1296 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact h_step_hyp_906 β
    · rw [hβ, Function.update_self]
      exact convex_measure_eq_lem_6882 (witt_subspace_eq_lem_3302 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvpoly_poly_coeff_le_lem_92 β

end PlacedTensorLiouville.Heights.ConvexMeasureNs182
