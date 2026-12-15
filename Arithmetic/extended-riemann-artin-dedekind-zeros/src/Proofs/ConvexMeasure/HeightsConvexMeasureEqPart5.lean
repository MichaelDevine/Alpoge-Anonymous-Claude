module

public import Proofs.ConvexMeasure.HeightsCardEventually6Part2
public import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIffPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
open ConvexMeasureIndexNs
variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem convex_measure_eq_of_exp_lem_10 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.ConvexMeasureNs492 Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.ConvexMeasureNs40 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.ConvexMeasureNs492 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := convex_measure_iff_lem_352.1 h
  have h_step_hyp_14250 : ∀ i, Loc fun ω β => V β i ω := fun i => MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i
  refine ConvexMeasureIndexNs2.convex_measure_prop_lem_500 (convex_measure_eq_lem_7324 (ConvexMeasureNs178.add (convex_measure_eq_lem_4398 h hi)
    (ConvexMeasureNs178.add (convex_measure_eventually_lem_90 (2 * |C|)) hC)) (fun _ => convex_measure_le_lem_3812 _ _) ?_)
    (fun i => ((l₀ i).mvpoly_poly_eq_lem_28 (h_step_hyp_14250 i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [exp_eventually_lem_2] with i matrix_eq_zero_lem_168
  refine (exp_abs_le_lem_16 (l₀ i) (h_step_hyp_14250 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos matrix_eq_zero_lem_168]
  congr 2
  field_simp

theorem convex_measure_eq_of_exp_lem_6 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.Below (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.ConvexMeasureNs52 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.ConvexMeasureNs752 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := convex_measure_eq_of_exp_lem_10 (V := Z ∘ e) (h.core_arithmetic_prop_lem_3572 α) (fun β => h.1 (e β))
    (h.convex_measure_prop_lem_722 α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.ConvexMeasureNs52 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.convex_measure_eq_lem_3530 hc⟩

theorem convex_measure_prop_of_log_exp_lem {Z₁ Z₀ : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.ConvexMeasureNs764 z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((expDef_50 (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (CoreArithmeticInjNs2.map fun ω β => V β i ω))) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 u • Z₁ + Z₀) z ∧ R.ConvexMeasureNs492 (IsAbelianHeightsLePred24 u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).mvpoly_poly_eq_lem_28 (l₀ i)
  refine ConvexMeasureIndexNs2.convex_measure_prop_lem_500 (convex_measure_eq_lem_7324 (ConvexMeasureNs178.add h (exp_eq_lem_38 (hu.mono fun i hi => hi.2)))
    (fun _ => convex_measure_le_lem_3812 _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := convex_measure_eq_lem_3416 (z i) hi.1
  exact (convex_measure_le_of_measurable_lem_60 (l₂ i) (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l β i) (IsLogLePred2 (z i) (u i)) (expDef_50 (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (exp_le_lem_642 (z i) hi.1))

theorem ConvexMeasureNs52.subsetEqualIndicator {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) : R.CoreArithmeticNs1252 Z fun α => R.matrix_linear_le_lem_4 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.ConvexMeasureNs178 fun i =>
      absMeasurableDef ((expDef_50 (z α i)).map fun x => x % (Q α i : ℤ)) (IsConvexMeasureLePred120 (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact convex_measure_eq_lem_7270.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432])
    · exact (exp_eq_lem_38 (exp_eventually_of_log_lem (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => convex_measure_le_lem_3812 _ _) fun i => exp_le_lem_552 _ (h1 α i)
  exact (h.2.2.add (ConvexMeasureNs178.core_arithmetic_prop_lem_8 hα)).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i =>
    (convex_measure_le_lem_2346 (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (sum_le_lem_110 _ _ (h1 · i)))

theorem CoreArithmeticNs1252.comp {Z : σ → convexMeasureDef_416} {t} (h : R.CoreArithmeticNs1252 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.CoreArithmeticNs1252 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have h_eq_hyp_8490 := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ h_eq_hyp_8490 (ext (fun _ q => R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 q)) hE fun _ => R.abs_eq_lem_138 1)
    (ext (fun α q => q = 1 ∨ R.matrix_linear_le_lem_4 (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := fun α => exp_le_lem_536 (u := Function.extend e Q 1 α i) (by exact_mod_cast h_eq_hyp_8490 α i)
  have h' := convex_measure_le_of_measurable_lem_20
    (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => IsConvexMeasureLePred120 (Function.extend e Q 1 α i))
  rw [convex_measure_eq_lem_1242] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem convex_measure_eq_of_exp_lem {X Y W : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) (hW : R.ConvexMeasureNs40 W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) CoreArithmeticInjNs2) :
    R.ConvexMeasureNs52 ![IsAbelianHeightsLePred24 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : ConvexMeasureIndexNs2 R X x fun _ : Unit => Y :=
    convex_measure_eq_lem_4398 (h.core_arithmetic_prop_lem_3572 0) (h.convex_measure_prop_lem_722 0 (fun _ => 1) (by decide))
  have hd := exp_eq_lem_38 (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := convex_measure_prop_of_log_exp_lem (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (convex_measure_eq_lem_7324 ((hW.convex_measure_eq_lem_3676.add hd).add (ConvexMeasureNs178.add hj hd)) (fun _ => convex_measure_le_lem_3812 _ _)
      (hQ.mono fun i hq =>
        exp_le_lem_70 (hW.1 () i) (h.1 0 i) (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact convex_measure_prop_lem_888 h₁ (h.core_arithmetic_prop_lem_3572 1) h₂

theorem convex_measure_exists_of_exp_lem {X Y X₂ Y₂ : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y])
    (h₂ : R.ConvexMeasureNs52 ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.IsAbsEqPred2 Q X X₂) :
    ∃ X₃, R.ConvexMeasureNs52 ![X₃, Y] ![x, y] ∧ R.ConvexMeasureNs52 ![X₃, Y₂] ![x, y] ∧ R.IsAbsEqPred2 Q X X₃ ∧
      R.IsAbsEqPred2 Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := core_arithmetic_eq_lem_5888 (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := convex_measure_eq_of_exp_lem h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := convex_measure_eq_of_exp_lem h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (IsAbelianHeightsLePred24 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.convex_measure_prop_lem_990 ?l (convex_measure_prop_lem_1696 c₂.1 ?l fun α => ?_),
    ConvexMeasureNs178.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    ConvexMeasureNs178.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [ConvexMeasureNs178.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), ConvexMeasureNs834.core_arithmetic_eq_lem_114 _]

section CombinatoricsGraphNs150
variable [DecidableEq σ] [DecidableEq τ]
theorem prime_exists_lem_16 {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (h : R.ConvexMeasureNs588 Z) :
    ∃ E, R.ConvexMeasureNs1482 Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    zmod_exists_lem_42 (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, convex_measure_eq_lem_7324 (prime_iff_lem_6.1 h)
    (fun _ => convex_measure_le_lem_3616 _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem ConvexMeasureNs1482.convex_measure_eq_lem_6824 {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (l : ∀ α i, Loc (Z α i)) :
    R.ConvexMeasureNs588 Z :=
  prime_iff_lem_6.2 (convex_measure_eq_lem_7324 h.2 (fun _ => convex_measure_le_lem_3812 _ _)
    (h.1.mono fun p hp => zmod_exists_lem_18 (fun α => l α p.1) hp))

theorem ConvexMeasureNs1482.comp {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (e : τ ↪ σ) :
    R.ConvexMeasureNs1482 (Z ∘ e) fun p => E p ∘ e :=
  convex_measure_eq_of_prime_surj_lem h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem ConvexMeasureNs1482.smul {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) :
    R.ConvexMeasureNs1482 (fun α => g • Z α) fun p α => convex_measure_eq_lem_1760 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.convex_measure_eq_lem_1760 (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (MatrixLinearNs370.convex_measure_eq_lem_3330 (g p.1) ((hp.1.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem ConvexMeasureNs1482.convex_measure_eq_lem_7200 {Z Z' : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) (e : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) :
    R.ConvexMeasureNs1482 Z' E := by
  refine ⟨h.1, convex_measure_eq_lem_7324 (h.2.add ((ConvexMeasureNs178.core_arithmetic_prop_lem_8 e).comp_tendsto R.tendsto_eventually_lem_6)) (fun _ => convex_measure_le_lem_3616 _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem ConvexMeasureNs1482.wittSubspaceDef_454 {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58}
    (hβ : R.ConvexMeasureNs88 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.ConvexMeasureNs1482 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := convex_measure_eq_of_prime_surj_lem (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => polyDef_76 α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((zmod_eventually_lem_2 hβ h0).mono fun p hp => surj_prop_lem_42 coeff_ne_zero_of_val_lem hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [polyDef_76, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [polyDef_76, hδ]

end CombinatoricsGraphNs150

theorem ConvexMeasureNs52.convex_measure_eq_lem_3992 {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z) : R.ConvexMeasureNs588 Z := by
  refine prime_iff_lem_6.2 (convex_measure_eq_lem_7324 ((h.2.2.add (ConvexMeasureNs178.core_arithmetic_prop_lem_8 fun (_ : σ) => convex_measure_eventually_lem_90 2)).comp_tendsto
    R.tendsto_eventually_lem_6) (fun _ => convex_measure_le_lem_3812 _ _) ?_)
  filter_upwards [exp_eventually_lem_14, R.tendsto_eventually_lem_6.eventually exp_eventually_lem_2,
    eventually_all.2 fun α => R.tendsto_eventually_lem_6.eventually (h.2.1 α).1] with p hq matrix_eq_zero_lem_168 hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (convex_measure_le_lem_2346 (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((sum_le_lem_110 (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (exp_le_lem_552 _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem ConvexMeasureNs588.comp {Z : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.ConvexMeasureNs588 (Z ∘ e) := by
  refine convex_measure_eq_lem_7324 h (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [prime_iff_lem_50] with p hp
  have := exp_le_lem_536 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := convex_measure_le_of_measurable_lem_20 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => IsConvexMeasureLePred120 ((p.2 : ℤ) ^ R.n))
  rwa [convex_measure_eq_lem_1242] at h'

theorem ConvexMeasureNs588.convex_measure_prop_lem_990 {Z Z' : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs588 Z' := by
  refine convex_measure_eq_lem_7324 ((IsBigO.comp_tendsto hl.symm R.tendsto_eq_lem_588).add h) (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [prime_iff_lem_50] with p hp
  have := exp_le_lem_536 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := convex_measure_le_of_measurable_lem_20 (MatrixLinearNs370.Loc.coreArithmeticDef_34 (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (CoreArithmeticInjNs2.map fun ω α => Z α p.1 ω)
  rw [convex_measure_eq_of_measurable_lem_4 (MatrixLinearNs370.Loc.coreArithmeticDef_34 (l · p.1))] at h'
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add h' le_rfl)

theorem ConvexMeasureNs588.wittSubspaceDef_454 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs588 Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {β χ : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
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
