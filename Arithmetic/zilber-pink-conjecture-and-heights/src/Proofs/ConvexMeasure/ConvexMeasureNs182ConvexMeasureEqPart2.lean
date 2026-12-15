module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs182
open ConvexMeasureNs2052 ConvexMeasureIndexNs

variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ] [DecidableEq σ]

def IsConvexMeasureEqPred10 (Q : ℕ → ℕ) (T X : convexMeasureDef_416) : convexMeasureDef_416 := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem convex_measure_prop_lem_1296 (Q : ℕ → ℕ) {T X : convexMeasureDef_416} (h_le_hyp_13528 : ∀ i, Loc (T i)) (val_fld_4726 : ∀ i, Loc (X i))
    (i : ℕ) : Loc (IsConvexMeasureEqPred10 Q T X i) :=
  ((h_le_hyp_13528 i).mvpoly_poly_eq_lem_28 (val_fld_4726 i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem convex_measure_eq_lem_1092 (Q : ℕ → ℕ) (T X : convexMeasureDef_416) (i ω) :
    X i ω ≡ IsConvexMeasureEqPred10 Q T X i ω [ZMOD Q i] := by
  simp [IsConvexMeasureEqPred10, Int.ModEq]

theorem convex_measure_eq_lem_6882 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X₂ X) (T : convexMeasureDef_416) :
    R.IsAbsEqPred2 Q X₂ (IsConvexMeasureEqPred10 Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (convex_measure_eq_lem_1092 Q T X i ω)), (·.trans (convex_measure_eq_lem_1092 Q T X i ω).symm)⟩

theorem convex_measure_prop_lem_800 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X₂ X) (T : convexMeasureDef_416) :
    R.ConvexMeasureNs834 (IsConvexMeasureEqPred10 Q T X₂) (IsConvexMeasureEqPred10 Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [IsConvexMeasureEqPred10, e.eq]

theorem witt_subspace_eq_lem_3302 (Q : ℕ → ℕ) (X : convexMeasureDef_416) : R.IsAbsEqPred2 Q X X :=
  R.convex_measure_eq_lem_7270.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem witt_subspace_eq_lem_34 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X X₂) : R.IsAbsEqPred2 Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem core_arithmetic_prop_of_prime_lem_2 {Q : ℕ → ℕ} {X Y Z : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X Y) (h' : R.IsAbsEqPred2 Q Y Z) :
    R.IsAbsEqPred2 Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem convex_measure_prop_of_measurable_lem_104 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : towerBound → ℤ}
    {g : towerBound → ι → ℤ} {g' : towerBound → γ} (h : IndepFun f g CoreArithmeticInjNs2) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' CoreArithmeticInjNs2 := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem convex_measure_prop_of_exp_lem_10 {τ : Type} [Fintype τ] {X T : convexMeasureDef_416} {x} {V : τ → convexMeasureDef_416} (hX : R.ConvexMeasureNs40 X x)
    (hT : R.ConvexMeasureNs40 T x) (l : ∀ β i, Loc (V β i)) (h_step_hyp_5732 : R.ConvexMeasureNs492 X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) CoreArithmeticInjNs2)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.ConvexMeasureNs40 (IsConvexMeasureEqPred10 Q T X) x ∧ R.ConvexMeasureNs492 (IsConvexMeasureEqPred10 Q T X) V := by
  have hd := exp_eq_lem_38 (R := R) (hQ.mono fun _ h => h.2)
  have h_le_hyp_13528 : ∀ i, Loc (T i) := hT.1 ()
  have val_fld_4726 : ∀ i, Loc (X i) := hX.1 ()
  rw [show IsConvexMeasureEqPred10 Q T X = IsAbelianHeightsLePred24 Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [IsConvexMeasureEqPred10, Pi.add_apply, convex_measure_eq_lem_7034, IsAbelianHeightsLePred24]]
  refine convex_measure_prop_of_log_exp_lem (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (h_le_hyp_13528 i).comp (· / (Q i : ℤ))) (fun i => (val_fld_4726 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.convex_measure_eq_lem_3676.add hd).add ((convex_measure_eq_lem_4398 hX h_step_hyp_5732).add hd))).mono'
      (Eventually.of_forall fun _ => convex_measure_le_lem_3812 _ _) (hQ.mono fun i h => ?_))
  exact exp_le_lem_70 (h_le_hyp_13528 i) (val_fld_4726 i) (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i) (x i) h.1 (hi i)

theorem convex_measure_prop_lem_1006 {A : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 A z) (α : σ) {X : convexMeasureDef_416}
    (hX : R.ConvexMeasureNs40 X (z α)) (hi : R.ConvexMeasureNs492 X fun β : {β // β ≠ α} => A β) :
    R.ConvexMeasureNs52 (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem convex_measure_prop_of_exp_lem_16 {A : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 A z) (α : σ) {T : convexMeasureDef_416}
    (hT : R.ConvexMeasureNs40 T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) CoreArithmeticInjNs2) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.ConvexMeasureNs52 (Function.update A α (IsConvexMeasureEqPred10 Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := convex_measure_prop_of_exp_lem_10 (h.core_arithmetic_prop_lem_3572 α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.convex_measure_prop_lem_722 α Subtype.val fun β => β.2)
    (fun i => convex_measure_prop_of_measurable_lem_104 (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact convex_measure_prop_lem_1006 h α hs hn

theorem convex_measure_prop_lem_1664 {A : σ → convexMeasureDef_416} {z} {α : σ} {X X' : convexMeasureDef_416}
    (h : R.ConvexMeasureNs52 (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.ConvexMeasureNs834 X X') :
    R.ConvexMeasureNs52 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.convex_measure_prop_lem_990 l' (convex_measure_prop_lem_1696 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using ConvexMeasureNs834.core_arithmetic_eq_lem_114 (R := R) (A β)

omit [Fintype σ] in
theorem convex_measure_eq_lem_7668 {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → convexMeasureDef_416)
    (X : convexMeasureDef_416) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem convex_measure_subset_of_exp_lem_2 {A C : σ → convexMeasureDef_416} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C A) z) {T : convexMeasureDef_416} (hT : R.ConvexMeasureNs40 T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) CoreArithmeticInjNs2) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : convexMeasureDef_416}
    (val_fld_4726 : ∀ i, Loc (X i)) (hX : R.IsAbsEqPred2 Q (A α) X) :
    ∀ s ⊆ insert α t, R.ConvexMeasureNs52 (s.piecewise (Function.update C α (IsConvexMeasureEqPred10 Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := convex_measure_prop_of_exp_lem_16 (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => convex_measure_prop_of_measurable_lem_104 (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert convex_measure_prop_lem_1664 hg (convex_measure_prop_lem_1296 Q (hT.1 ()) val_fld_4726)
      (convex_measure_prop_lem_800 (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [convex_measure_eq_lem_7668 hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem convex_measure_subset_of_exp_lem {Z Z₂ : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (h₂ : R.ConvexMeasureNs52 Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.IsAbsEqPred2 (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → convexMeasureDef_416, (∀ α i, Loc (C α i)) ∧ (∀ α, R.IsAbsEqPred2 (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.ConvexMeasureNs52 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => witt_subspace_eq_lem_3302 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, h_step_hyp_906, mvpoly_poly_coeff_le_lem_92, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := core_arithmetic_eq_lem_5888 (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [h_step_hyp_906 γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (IsConvexMeasureEqPred10 (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      convex_measure_subset_of_exp_lem_2 h₁ hT (fun i => convex_measure_prop_of_measurable_lem_104 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (witt_subspace_eq_lem_3302 _ _),
      convex_measure_subset_of_exp_lem_2 h₂' hT (fun i => convex_measure_prop_of_measurable_lem_104 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (witt_subspace_eq_lem_34 (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using convex_measure_prop_lem_1296 (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using h_step_hyp_906 β i
    · by_cases hb : β = α
      · subst hb; simpa using convex_measure_eq_lem_6882 (witt_subspace_eq_lem_3302 (R := R) (Q β) (Z β)) T
      · simpa [hb] using mvpoly_poly_coeff_le_lem_92 β

end PlacedTensorLiouville.Heights.ConvexMeasureNs182
