module

public import Proofs.ConvexMeasure.HeightsCardEventually6
public import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIff

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
open ConvexMeasureIndexNs
variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem convex_measure_eq_of_exp_lem_10 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (l : ∀ β i, Loc (V β i)) (hi : R.ConvexMeasureNs492 Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.ConvexMeasureNs40 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ConvexMeasureNs492 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨h_step_hyp_60890, hz, -⟩ := convex_measure_iff_lem_352.1 h
  have h_step_hyp_14250 := fun i => MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i
  refine ConvexMeasureIndexNs2.convex_measure_prop_lem_500 ?_ (fun i => ((h_step_hyp_60890 i).mvpoly_poly_eq_lem_28 (h_step_hyp_14250 i)).comp fun c => c.1 + f i c.2) l hz
  refine convex_measure_eq_lem_7324 (IsBigO.add (convex_measure_eq_lem_4398 h hi) (IsBigO.add (convex_measure_eventually_lem_90 (2 * |C|)) hb)) (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [exp_eventually_lem_2] with i matrix_eq_zero_lem_168
  refine (exp_abs_le_lem_16 (h_step_hyp_60890 i) (h_step_hyp_14250 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos matrix_eq_zero_lem_168, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem convex_measure_eq_of_exp_lem_6 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.ConvexMeasureNs52 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.ConvexMeasureNs752 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := convex_measure_eq_of_exp_lem_10 (h.core_arithmetic_prop_lem_3572 α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.convex_measure_prop_lem_722 α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.ConvexMeasureNs52 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.convex_measure_eq_lem_3530 h₃⟩
theorem convex_measure_prop_of_log_exp_lem {Z₁ Z₀ : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.ConvexMeasureNs764 z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((expDef_50 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (CoreArithmeticInjNs2.map fun ω β => V β i ω))) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • Z₁ + Z₀) z ∧ R.ConvexMeasureNs492 (IsAbelianHeightsLePred24 u • Z₁ + Z₀) V := by
  refine ConvexMeasureIndexNs2.convex_measure_prop_lem_500 ?_ (fun i => ((l₁ i).mvpoly_poly_eq_lem_28 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine convex_measure_eq_lem_7324 (IsBigO.add h (exp_eq_lem_38 (hu.mono fun _ h => h.2))) (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [hu] with i hu
  have := convex_measure_eq_lem_3416 (z i) hu.1
  exact (convex_measure_le_of_measurable_lem_60 ((l₁ i).mvpoly_poly_eq_lem_28 (l₀ i)) (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (exp_le_lem_642 _ hu.1))
theorem ConvexMeasureNs52.subsetEqualIndicator {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) : R.CoreArithmeticNs1252 Z fun α => R.matrix_linear_le_lem_4 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.ConvexMeasureNs178 fun i => absMeasurableDef ((expDef_50 (z α i)).map fun x => x % (Q α i : ℤ)) (IsConvexMeasureLePred120 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432]
      exact isBigO_zero _ _
    · exact convex_measure_eq_lem_7324 (exp_eq_lem_38 (exp_eventually_of_log_lem (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => convex_measure_le_lem_3812 _ _)
        (Eventually.of_forall fun i => exp_le_lem_552 _ (h1 α i))
  refine convex_measure_eq_lem_7324 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => convex_measure_le_lem_3812 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (convex_measure_le_lem_2346 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((sum_le_lem_110 _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem CoreArithmeticNs1252.comp {Z : σ → convexMeasureDef_416} {t} (h : R.CoreArithmeticNs1252 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.CoreArithmeticNs1252 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have core_arithmetic_prop_lem_2620 : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have h_mem_hyp_3830 : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h_eq_hyp_8490 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases h_mem_hyp_3830 α with ⟨β, rfl⟩ | hα
    · rw [core_arithmetic_prop_lem_2620]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h_eq_hyp_8490 (fun α => ?_) fun α => ?_
  · refine convex_measure_eq_lem_7324 h' (fun _ => convex_measure_le_lem_3812 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => exp_le_lem_536 (u := Q' α i) (by exact_mod_cast h_eq_hyp_8490 α i)
    have hle := convex_measure_le_of_measurable_lem_20 ((MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => IsConvexMeasureLePred120 (Q' α i))
    rw [convex_measure_eq_lem_1242] at hle
    simpa only [Function.comp_def, core_arithmetic_prop_lem_2620] using hle
  · rcases h_mem_hyp_3830 α with ⟨β, rfl⟩ | hα
    · rw [core_arithmetic_prop_lem_2620]
      exact hE β
    · rw [hα]
      exact abs_eq_lem_138 1
  · rcases h_mem_hyp_3830 α with ⟨β, rfl⟩ | hα
    · rw [core_arithmetic_prop_lem_2620]
      exact hQ β
    · exact Or.inl hα
theorem convex_measure_exists_of_exp_lem {X Y X₂ Y₂ : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (h₂ : R.ConvexMeasureNs52 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.IsAbsEqPred2 Q X X₂) :
    ∃ X₃, R.ConvexMeasureNs52 ![X₃, Y] ![x, y] ∧ R.ConvexMeasureNs52 ![X₃, Y₂] ![x, y] ∧ R.IsAbsEqPred2 Q X X₃ ∧ R.IsAbsEqPred2 Q X₃ X₂ := by
  have val_fld_4726 : ∀ i, Loc (X i) := h.1 0
  have val_fld_2586 : ∀ i, Loc (Y i) := h.1 1
  have h_step_hyp_14420 : ∀ i, Loc (X₂ i) := h₂.1 0
  have h_step_hyp_35746 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.ConvexMeasureNs764 x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := core_arithmetic_eq_lem_5888 l hx
  have ideal_mem_lem_64 := (convex_measure_iff_lem_352.1 hW).1
  have key : ∀ {A B : convexMeasureDef_416}, R.ConvexMeasureNs52 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) CoreArithmeticInjNs2) →
      R.ConvexMeasureNs52 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : ConvexMeasureIndexNs2 R A x fun _ : Unit => B := convex_measure_eq_lem_4398 (hAB.core_arithmetic_prop_lem_3572 0) (hAB.convex_measure_prop_lem_722 0 (fun _ => 1) (by simp))
    have hn := exp_eq_lem_38 (hQ.mono fun _ h => h.2)
    have h₃ := convex_measure_prop_of_log_exp_lem (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (ideal_mem_lem_64 i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (convex_measure_eq_lem_7324 (((convex_measure_iff_lem_352.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => convex_measure_le_lem_3812 _ _)
        (hQ.mono fun i hQ => exp_le_lem_70 (ideal_mem_lem_64 i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact convex_measure_prop_lem_888 h₃.1 (hAB.core_arithmetic_prop_lem_3572 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have absDef_164 : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, h_step_hyp_35746]
  refine ⟨_, c₁, c₂.convex_measure_prop_lem_990 l₃ (convex_measure_prop_lem_1696 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine convex_measure_eq_lem_7324 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact ConvexMeasureNs834.core_arithmetic_eq_lem_114 _
  · simp only [IsAbsEqPred2, absDef_164, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact convex_measure_eq_lem_7324 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((absDef_164 i ω).symm.trans hc))

section CombinatoricsGraphNs150
variable [DecidableEq σ] [DecidableEq τ]
theorem prime_exists_lem_16 {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (h : R.ConvexMeasureNs588 Z) : ∃ E, R.ConvexMeasureNs1482 Z E := by
  choose E hE h_exp_le_hyp_114 using fun p : ℕ × Nat.Primes =>
    zmod_exists_lem_42 (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    convex_measure_eq_lem_7324 (prime_iff_lem_6.1 h) (fun _ => convex_measure_le_lem_3616 _) (Eventually.of_forall h_exp_le_hyp_114)⟩
theorem ConvexMeasureNs1482.convex_measure_eq_lem_6824 {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (l : ∀ α i, Loc (Z α i)) : R.ConvexMeasureNs588 Z :=
  prime_iff_lem_6.2 (convex_measure_eq_lem_7324 h.2 (fun _ => convex_measure_le_lem_3812 _ _) (h.1.mono fun p hp => zmod_exists_lem_18 (fun α => l α p.1) hp))
theorem ConvexMeasureNs1482.comp {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (e : τ ↪ σ) : R.ConvexMeasureNs1482 (Z ∘ e) fun p => E p ∘ e :=
  convex_measure_eq_of_prime_surj_lem h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem ConvexMeasureNs1482.smul {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) :
    R.ConvexMeasureNs1482 (fun α => g • Z α) fun p α => convex_measure_eq_lem_1760 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.convex_measure_eq_lem_1760 (g p.1), convex_measure_eq_lem_7324 h.2 (fun _ => convex_measure_le_lem_3616 _) (h.1.mono fun p hp => ?_)⟩
  exact (MatrixLinearNs370.convex_measure_eq_lem_3330 (g p.1) ((hp.1.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem ConvexMeasureNs1482.convex_measure_eq_lem_7200 {Z Z' : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (e : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) : R.ConvexMeasureNs1482 Z' E := by
  refine ⟨h.1, convex_measure_eq_lem_7324 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_eventually_lem_6))
    (fun _ => convex_measure_le_lem_3616 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases IsConvexMeasureExistsPred82 : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [IsConvexMeasureExistsPred82]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, IsConvexMeasureExistsPred82⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem ConvexMeasureNs1482.wittSubspaceDef_454 {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.ConvexMeasureNs1482 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := convex_measure_eq_of_prime_surj_lem h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => polyDef_76 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((zmod_eventually_lem_2 hβ h0).mono fun p hp => surj_prop_lem_42 coeff_ne_zero_of_val_lem hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [polyDef_76, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [polyDef_76]
  · simp [polyDef_76, hδ]
end CombinatoricsGraphNs150

theorem ConvexMeasureNs52.convex_measure_eq_lem_3992 {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z) : R.ConvexMeasureNs588 Z := by
  have hn := (h.2.2.add (convex_measure_eventually_lem_90 (Fintype.card σ * 2))).comp_tendsto R.tendsto_eventually_lem_6
  refine prime_iff_lem_6.2 (convex_measure_eq_lem_7324 hn (fun _ => convex_measure_le_lem_3812 _ _) ?_)
  filter_upwards [exp_eventually_lem_14, R.tendsto_eventually_lem_6.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_eventually_lem_6.eventually exp_eventually_lem_2] with p hp hz matrix_eq_zero_lem_168
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (convex_measure_le_lem_2346 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((sum_le_lem_110 _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (exp_le_lem_552 _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem ConvexMeasureNs588.comp {Z : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.ConvexMeasureNs588 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := prime_exists_lem_16 l h
  exact (hE.comp e).convex_measure_eq_lem_6824 fun β => l (e β)
theorem ConvexMeasureNs588.convex_measure_prop_lem_990 {Z Z' : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs588 Z' := by
  refine prime_iff_lem_6.2 (convex_measure_eq_lem_7324 ((IsBigO.comp_tendsto hl.symm R.tendsto_eventually_lem_6).add (prime_iff_lem_6.1 h))
    (fun _ => convex_measure_le_lem_3812 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := convex_measure_le_lem_2346 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (CoreArithmeticInjNs2.map fun ω α => Z α p.1 ω)
  rwa [convex_measure_eq_of_measurable_lem_4 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => l α p.1)] at this
theorem ConvexMeasureNs588.wittSubspaceDef_454 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.ConvexMeasureNs588 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := prime_exists_lem_16 l h
  refine (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem hβ h0).convex_measure_eq_lem_6824 fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).mvpoly_poly_eq_lem_28 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
