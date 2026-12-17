module

public import Proofs.Measure.MeasurePrimeTendstoLe3
public import Proofs.Measure.MeasurableMeasureZmodLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs6363
open AuxNs594
variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem of_exp_lem_12 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z) (l : ∀ β i, Loc (V β i)) (hi : R.AuxNs1655 Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.AuxNs1162 (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.AuxNs131 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.AuxNs1655 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨h_step_53872, hz, -⟩ := aux_iff_lem_2029.1 h
  have h_step_12565 := fun i => aux_sym_1256.Loc.aux_decl_151 fun β => l β i
  refine AuxNs4045.aux_lem_9687 ?_ (fun i => ((h_step_53872 i).aux_sym_352 (h_step_12565 i)).comp fun c => c.1 + f i c.2) l hz
  refine of_eventually_filter_lem_45 (IsBigO.add (aux_lem_19568 h hi) (IsBigO.add (aux_lem_21035 (2 * |C|)) hb)) (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [eventually_filter_lt_lem_3] with i aux_sym_5952
  refine (exp_prod_le_lem_2 (h_step_53872 i) (h_step_12565 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos aux_sym_5952, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
theorem of_exp_lem_6 [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.AuxNs1162 (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.AuxNs212 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.AuxNs2429 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := of_exp_lem_12 (h.aux_sym_10048 α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.aux_lem_13556 α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.AuxNs212 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.aux_lem_15678 h₃⟩
theorem of_eventually_filter_lem_4 {Z₁ Z₀ : auxDef_6683} {z} {V : τ → auxDef_6683} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.AuxNs2477 z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((aux_decl_805 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (aux_sym_7730.map fun ω β => V β i ω))) :
    R.AuxNs131 (aux_sym_2745 u • Z₁ + Z₀) z ∧ R.AuxNs1655 (aux_sym_2745 u • Z₁ + Z₀) V := by
  refine AuxNs4045.aux_lem_9687 ?_ (fun i => ((l₁ i).aux_sym_352 (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine of_eventually_filter_lem_45 (IsBigO.add h (exp_of_eventually_filter_lem (hu.mono fun _ h => h.2))) (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [hu] with i hu
  have := aux_lem_15130 (z i) hu.1
  exact (prod_le_of_measurable_measure_lem_2 ((l₁ i).aux_sym_352 (l₀ i)) (aux_sym_1256.Loc.aux_decl_151 fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (exp_le_lem_335 _ hu.1))
theorem AuxNs212.aux_decl_215 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) : R.aux_sym_3254 Z fun α => R.aux_decl_53 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.AuxNs803 fun i => aux_sym_5955 ((aux_decl_805 (z α i)).map fun x => x % (Q α i : ℤ)) (measureDef_15 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2]
      exact isBigO_zero _ _
    · exact of_eventually_filter_lem_45 (exp_of_eventually_filter_lem (eventually_filter_le_of_log_lem_2 (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => le_of_measure_lem_10 _ _)
        (Eventually.of_forall fun i => exp_le_lem_286 _ (h1 α i))
  refine of_eventually_filter_lem_45 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => le_of_measure_lem_10 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (measure_le_lem_12 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((measure_sum_le_lem _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
theorem aux_sym_3254.comp {Z : σ → auxDef_6683} {t} (h : R.aux_sym_3254 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.aux_sym_3254 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have aux_sym_7472 : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have h_step_49023 : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h_step_48525 : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases h_step_49023 α with ⟨β, rfl⟩ | hα
    · rw [aux_sym_7472]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h_step_48525 (fun α => ?_) fun α => ?_
  · refine of_eventually_filter_lem_45 h' (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => aux_lem_26072 (u := Q' α i) (by exact_mod_cast h_step_48525 α i)
    have hle := le_of_measurable_measure_lem_6 ((aux_sym_1256.Loc.aux_decl_151 fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => measureDef_15 (Q' α i))
    rw [measure_eq_lem_5] at hle
    simpa only [Function.comp_def, aux_sym_7472] using hle
  · rcases h_step_49023 α with ⟨β, rfl⟩ | hα
    · rw [aux_sym_7472]
      exact hE β
    · rw [hα]
      exact aux_lem_2524 1
  · rcases h_step_49023 α with ⟨β, rfl⟩ | hα
    · rw [aux_sym_7472]
      exact hQ β
    · exact Or.inl hα
theorem exists_of_eventually_filter_lem {X Y X₂ Y₂ : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) (h₂ : R.AuxNs212 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.aux_decl_141 Q X X₂) :
    ∃ X₃, R.AuxNs212 ![X₃, Y] ![x, y] ∧ R.AuxNs212 ![X₃, Y₂] ![x, y] ∧ R.aux_decl_141 Q X X₃ ∧ R.aux_decl_141 Q X₃ X₂ := by
  have aux_sym_7812 : ∀ i, Loc (X i) := h.1 0
  have aux_sym_4378 : ∀ i, Loc (Y i) := h.1 1
  have h_step_12708 : ∀ i, Loc (X₂ i) := h₂.1 0
  have h_step_31533 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.AuxNs2477 x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := aux_sym_2695 l hx
  have aux_sym_3329 := (aux_iff_lem_2029.1 hW).1
  have key : ∀ {A B : auxDef_6683}, R.AuxNs212 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) aux_sym_7730) →
      R.AuxNs212 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : AuxNs4045 R A x fun _ : Unit => B := aux_lem_19568 (hAB.aux_sym_10048 0) (hAB.aux_lem_13556 0 (fun _ => 1) (by simp))
    have hn := exp_of_eventually_filter_lem (hQ.mono fun _ h => h.2)
    have h₃ := of_eventually_filter_lem_4 (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (aux_sym_3329 i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (of_eventually_filter_lem_45 (((aux_iff_lem_2029.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => le_of_measure_lem_10 _ _)
        (hQ.mono fun i hQ => exp_prod_le_lem (aux_sym_3329 i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact aux_lem_16904 h₃.1 (hAB.aux_sym_10048 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have aux_sym_3024 : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, h_step_31533]
  refine ⟨_, c₁, c₂.aux_lem_19118 l₃ (aux_lem_31016 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine of_eventually_filter_lem_45 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact AuxNs2649.aux_sym_169 _
  · simp only [aux_decl_141, aux_sym_3024, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact of_eventually_filter_lem_45 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((aux_sym_3024 i ω).symm.trans hc))

section AuxNs1163
variable [DecidableEq σ] [DecidableEq τ]
theorem aux_lem_4050 {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (h : R.AuxNs1924 Z) : ∃ E, R.aux_sym_7357 Z E := by
  choose E hE h_step_42058 using fun p : ℕ × Nat.Primes =>
    measure_zmod_le_lem_2 (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE,
    of_eventually_filter_lem_45 (measure_iff_lem.1 h) (fun _ => aux_sym_9130 _) (Eventually.of_forall h_step_42058)⟩
theorem aux_sym_7357.aux_lem_29610 {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (l : ∀ α i, Loc (Z α i)) : R.AuxNs1924 Z :=
  measure_iff_lem.2 (of_eventually_filter_lem_45 h.2 (fun _ => le_of_measure_lem_10 _ _) (h.1.mono fun p hp => measure_zmod_le_lem (fun α => l α p.1) hp))
theorem aux_sym_7357.comp {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (e : τ ↪ σ) : R.aux_sym_7357 (Z ∘ e) fun p => E p ∘ e :=
  of_zmod_eventually_lem h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
theorem aux_sym_7357.smul {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (l : ∀ α i, Loc (Z α i)) (g : aux_sym_7646) :
    R.aux_sym_7357 (fun α => g • Z α) fun p α => aux_decl_574 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.aux_decl_574 (g p.1), of_eventually_filter_lem_45 h.2 (fun _ => aux_sym_9130 _) (h.1.mono fun p hp => ?_)⟩
  exact (aux_sym_1256.aux_eq_lem_7317 (g p.1) ((hp.1.aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
theorem aux_sym_7357.aux_lem_31228 {Z Z' : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (e : ∀ α, R.AuxNs2649 (Z α) (Z' α)) : R.aux_sym_7357 Z' E := by
  refine ⟨h.1, of_eventually_filter_lem_45 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendsto_filter_lem_3))
    (fun _ => aux_sym_9130 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases aux_sym_5944 : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [aux_sym_5944]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, aux_sym_5944⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
theorem aux_sym_7357.aux_sym_4519 {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) {α γ : σ} (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.aux_sym_7357 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := of_zmod_eventually_lem h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => auxDef_6973 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((zmod_eventually_of_filter_lem hβ h0).mono fun p hp => aux_surjective_lem_35 aux_sym_8036 hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [auxDef_6973, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [auxDef_6973]
  · simp [auxDef_6973, hδ]
end AuxNs1163

theorem AuxNs212.aux_lem_17768 {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z) : R.AuxNs1924 Z := by
  have hn := (h.2.2.add (aux_lem_21035 (Fintype.card σ * 2))).comp_tendsto R.tendsto_filter_lem_3
  refine measure_iff_lem.2 (of_eventually_filter_lem_45 hn (fun _ => le_of_measure_lem_10 _ _) ?_)
  filter_upwards [eventually_exp_le_lem, R.tendsto_filter_lem_3.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendsto_filter_lem_3.eventually eventually_filter_lt_lem_3] with p hp hz aux_sym_5952
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (measure_le_lem_12 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((measure_sum_le_lem _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (exp_le_lem_286 _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
  linarith [Real.exp_le_exp.2 (hz α)]
theorem AuxNs1924.comp {Z : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.AuxNs1924 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := aux_lem_4050 l h
  exact (hE.comp e).aux_lem_29610 fun β => l (e β)
theorem AuxNs1924.aux_lem_19118 {Z Z' : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') : R.AuxNs1924 Z' := by
  refine measure_iff_lem.2 (of_eventually_filter_lem_45 ((IsBigO.comp_tendsto hl.symm R.tendsto_filter_lem_3).add (measure_iff_lem.1 h))
    (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := measure_le_lem_12 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (aux_sym_7730.map fun ω α => Z α p.1 ω)
  rwa [eq_of_measurable_lem (aux_sym_1256.Loc.aux_decl_151 fun α => l α p.1)] at this
theorem AuxNs1924.aux_sym_4519 [DecidableEq σ] {Z : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283} (hβ : R.AuxNs408 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.AuxNs1924 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := aux_lem_4050 l h
  refine (hE.aux_sym_4519 aux_sym_8036 hβ h0).aux_lem_29610 fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).aux_sym_352 (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end AuxNs6363

end aux_sym_4249.AuxNs1028
