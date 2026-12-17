module

public import Proofs.Measure.MeasurePrimeTendstoLe4
public import Proofs.Measure.MeasurableMeasureZmodLe11

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs6363
open AuxNs594
variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]
theorem of_exp_lem_12 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z)
    (l : ∀ β i, Loc (V β i)) (hi : R.AuxNs1655 Z V) (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.AuxNs1162 (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.AuxNs131 (fun i ω => Z i ω + f i fun β => V β i ω) z ∧
      R.AuxNs1655 (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨l₀, hz, -⟩ := aux_iff_lem_2029.1 h
  have h_step_12565 : ∀ i, Loc fun ω β => V β i ω := fun i => aux_sym_1256.Loc.aux_decl_151 fun β => l β i
  refine AuxNs4045.aux_lem_9687 (of_eventually_filter_lem_45 (AuxNs803.add (aux_lem_19568 h hi)
    (AuxNs803.add (aux_lem_21035 (2 * |C|)) hC)) (fun _ => le_of_measure_lem_10 _ _) ?_)
    (fun i => ((l₀ i).aux_sym_352 (h_step_12565 i)).comp fun c => c.1 + f i c.2) l hz
  filter_upwards [eventually_filter_lt_lem_3] with i aux_sym_5952
  refine (exp_prod_le_lem_2 (l₀ i) (h_step_12565 i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos aux_sym_5952]
  congr 2
  field_simp

theorem of_exp_lem_6 [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z)
    (α : σ) (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.AuxNs1162 (fun i ω => f i fun β => Z β i ω)
      fun i => C * Real.exp (z α i) / R.J i) :
    R.AuxNs212 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.AuxNs2429 Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  have hf' : ∀ i (x : σ → ℤ), (f i fun β => if β = α then 0 else x β) = f i x :=
    fun i x => hf i fun β hβ => by simp_all
  obtain ⟨hs, hn⟩ := of_exp_lem_12 (V := Z ∘ e) (h.aux_sym_10048 α) (fun β => h.1 (e β))
    (h.aux_lem_13556 α e fun β => β.2) (fun i x => f i fun β => if hβ : β = α then 0 else x ⟨β, hβ⟩)
    (by simpa [e, hf'] using hb)
  have hc : R.AuxNs212 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert ((h.comp e).option hs hn).comp ⟨fun β => if hβ : β = α then none else some ⟨β, hβ⟩,
      fun β γ => by by_cases hβ : β = α <;> by_cases hγ : γ = α <;> simp_all⟩ using 1 <;>
      funext β <;> by_cases hβ : β = α <;> subst_vars <;> simp [*, e]
  exact ⟨hc, h.aux_lem_15678 hc⟩

theorem of_eventually_filter_lem_4 {Z₁ Z₀ : auxDef_6683} {z} {V : τ → auxDef_6683} (l₁ : ∀ i, Loc (Z₁ i))
    (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i)) (hz : R.AuxNs2477 z) (u : ℕ → ℕ)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((aux_decl_805 (z i - Real.log (u i))).prod
        (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod (aux_sym_7730.map fun ω β => V β i ω))) :
    R.AuxNs131 (aux_sym_2745 u • Z₁ + Z₀) z ∧ R.AuxNs1655 (aux_sym_2745 u • Z₁ + Z₀) V := by
  have l₂ : ∀ i, Loc fun ω => (Z₁ i ω, Z₀ i ω) := fun i => (l₁ i).aux_sym_352 (l₀ i)
  refine AuxNs4045.aux_lem_9687 (of_eventually_filter_lem_45 (AuxNs803.add h (exp_of_eventually_filter_lem (hu.mono fun i hi => hi.2)))
    (fun _ => le_of_measure_lem_10 _ _) ?_) (fun i => (l₂ i).comp fun c => (u i : ℤ) * c.1 + c.2) l hz
  filter_upwards [hu] with i hi
  have := aux_lem_15130 (z i) hi.1
  exact (prod_le_of_measurable_measure_lem_2 (l₂ i) (aux_sym_1256.Loc.aux_decl_151 fun β => l β i) (measureLogProdDef (z i) (u i)) (aux_decl_805 (z i))
    fun c => (u i : ℤ) * c.1 + c.2).trans (add_le_add le_rfl (exp_le_lem_335 (z i) hi.1))

theorem AuxNs212.aux_decl_215 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) : R.aux_sym_3254 Z fun α => R.aux_decl_53 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.AuxNs803 fun i =>
      aux_sym_5955 ((aux_decl_805 (z α i)).map fun x => x % (Q α i : ℤ)) (measureDef_15 (Q α i)) := fun α => by
    rcases hQ α with e | e
    · exact aux_lem_31535.congr' (Eventually.of_forall fun i => by
      simp only [e, Pi.one_apply, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2])
    · exact (exp_of_eventually_filter_lem (eventually_filter_le_of_log_lem_2 (h.2.1 α) (h1 α) (hE α) e)).mono
        (fun _ => le_of_measure_lem_10 _ _) fun i => exp_le_lem_286 _ (h1 α i)
  exact (h.2.2.add (AuxNs803.aux_sym_39 hα)).mono (fun _ => le_of_measure_lem_10 _ _) fun i =>
    (measure_le_lem_12 (h.1 · i) _ (fun α => by exact_mod_cast h1 α i) _).trans
      (add_le_add le_rfl (measure_sum_le_lem _ _ (h1 · i)))

theorem aux_sym_3254.comp {Z : σ → auxDef_6683} {t} (h : R.aux_sym_3254 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.aux_sym_3254 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  have ext : ∀ P : σ → (ℕ → ℕ) → Prop, (∀ b, P (e b) (Q b)) → (∀ α, P α 1) →
      ∀ α, P α (Function.extend e Q 1 α) := fun P hb h1 α => by
    classical
    rw [Function.extend_def]
    split_ifs with h
    · have := hb h.choose
      rwa [h.choose_spec] at this
    exact h1 α
  have h_step_48525 := ext (fun _ q => ∀ i, 1 ≤ q i) h1 fun _ _ => le_rfl
  refine (h _ h_step_48525 (ext (fun _ q => R.AuxNs408 (aux_sym_2745 q)) hE fun _ => R.aux_lem_2524 1)
    (ext (fun α q => q = 1 ∨ R.aux_decl_53 (fun i => Real.log (q i)) < t α) hQ fun _ => Or.inl rfl)).mono
    (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := fun α => aux_lem_26072 (u := Function.extend e Q 1 α i) (by exact_mod_cast h_step_48525 α i)
  have h' := le_of_measurable_measure_lem_6
    (aux_sym_1256.Loc.aux_decl_151 fun α => (l α i).comp (· % (Function.extend e Q 1 α i : ℤ)))
    (fun x b => x (e b)) (Measure.pi fun α => measureDef_15 (Function.extend e Q 1 α i))
  rw [measure_eq_lem_5] at h'
  simpa only [e.injective.extend_apply, Function.comp_apply] using h'

private theorem of_eventually_filter_lem_2 {X Y W : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y]) (hW : R.AuxNs131 W x)
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i))
    (hi : ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (X i ω, fun _ : Unit => Y i ω)) aux_sym_7730) :
    R.AuxNs212 ![aux_sym_2745 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ), Y]
      ![x, y] := by
  have hj : AuxNs4045 R X x fun _ : Unit => Y :=
    aux_lem_19568 (h.aux_sym_10048 0) (h.aux_lem_13556 0 (fun _ => 1) (by decide))
  have hd := exp_of_eventually_filter_lem (hQ.mono fun _ h => h.2)
  obtain ⟨h₁, h₂⟩ := of_eventually_filter_lem_4 (fun i => (hW.1 () i).comp (· / (Q i : ℤ)))
    (fun i => (h.1 0 i).comp (· % (Q i : ℤ))) (fun _ => h.1 1) (hW.2.1 ()) Q hQ
    (of_eventually_filter_lem_45 ((hW.aux_lem_16369.add hd).add (AuxNs803.add hj hd)) (fun _ => le_of_measure_lem_10 _ _)
      (hQ.mono fun i hq =>
        exp_prod_le_lem (hW.1 () i) (h.1 0 i) (aux_sym_1256.Loc.aux_decl_151 fun _ => h.1 1 i) (x i) hq.1 (hi i)))
  exact aux_lem_16904 h₁ (h.aux_sym_10048 1) h₂

theorem exists_of_eventually_filter_lem {X Y X₂ Y₂ : auxDef_6683} {x y} (h : R.AuxNs212 ![X, Y] ![x, y])
    (h₂ : R.AuxNs212 ![X₂, Y₂] ![x, y]) (Q : ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.aux_decl_141 Q X X₂) :
    ∃ X₃, R.AuxNs212 ![X₃, Y] ![x, y] ∧ R.AuxNs212 ![X₃, Y₂] ![x, y] ∧ R.aux_decl_141 Q X X₃ ∧
      R.aux_decl_141 Q X₃ X₂ := by
  obtain ⟨W, hW, hi⟩ := aux_sym_2695 (Z := Sum.elim ![X, Y] ![X₂, Y₂])
    (fun | .inl a => h.1 a | .inr a => h₂.1 a) (h.2.1 0)
  have c₁ := of_eventually_filter_lem_2 h hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inl 0), fun _ : Unit => v (.inl 1)))
    measurable_id Measurable.of_discrete
  have c₂ := of_eventually_filter_lem_2 h₂ hW Q hQ fun i => (hi i).comp (φ := id)
    (ψ := fun v : Fin 2 ⊕ Fin 2 → ℤ => (v (.inr 0), fun _ : Unit => v (.inr 1)))
    measurable_id Measurable.of_discrete
  have e : ∀ i ω, X i ω ≡ (aux_sym_2745 Q • (fun i ω => W i ω / (Q i : ℤ)) + fun i ω => X i ω % (Q i : ℤ))
      i ω [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  refine ⟨_, c₁, c₂.aux_lem_19118 ?l (aux_lem_31016 c₂.1 ?l fun α => ?_),
    AuxNs803.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω => (hω (e i ω)).elim,
    AuxNs803.mono hX (fun _ => measureReal_nonneg) fun i =>
      measureReal_mono fun ω hω h' => hω ((e i ω).symm.trans h')⟩
  · intro α; fin_cases α; exacts [c₁.1 0, h₂.1 1]
  fin_cases α
  exacts [AuxNs803.mono hX (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω h' => hω (by simp [h'.eq]), AuxNs2649.aux_sym_169 _]

section AuxNs1163
variable [DecidableEq σ] [DecidableEq τ]
theorem aux_lem_4050 {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (h : R.AuxNs1924 Z) :
    ∃ E, R.aux_sym_7357 Z E := by
  choose E hE using fun p : ℕ × Nat.Primes =>
    measure_zmod_le_lem_2 (q := (p.2 : ℕ) ^ R.n) fun α => l α p.1
  exact ⟨E, Eventually.of_forall fun p => (hE p).1, of_eventually_filter_lem_45 (measure_iff_lem.1 h)
    (fun _ => aux_sym_9130 _) (Eventually.of_forall fun p => (hE p).2)⟩

theorem aux_sym_7357.aux_lem_29610 {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (l : ∀ α i, Loc (Z α i)) :
    R.AuxNs1924 Z :=
  measure_iff_lem.2 (of_eventually_filter_lem_45 h.2 (fun _ => le_of_measure_lem_10 _ _)
    (h.1.mono fun p hp => measure_zmod_le_lem (fun α => l α p.1) hp))

theorem aux_sym_7357.comp {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (e : τ ↪ σ) :
    R.aux_sym_7357 (Z ∘ e) fun p => E p ∘ e :=
  of_zmod_eventually_lem h (fun _ => AddMonoidHom.mk' (· ∘ e) fun _ _ => rfl)
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl

theorem aux_sym_7357.smul {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (l : ∀ α i, Loc (Z α i)) (g : aux_sym_7646) :
    R.aux_sym_7357 (fun α => g • Z α) fun p α => aux_decl_574 (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.aux_decl_574 (g p.1), h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [h.1] with p hp
  exact (aux_sym_1256.aux_eq_lem_7317 (g p.1) ((hp.1.aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).symm

theorem aux_sym_7357.aux_lem_31228 {Z Z' : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) (e : ∀ α, R.AuxNs2649 (Z α) (Z' α)) :
    R.aux_sym_7357 Z' E := by
  refine ⟨h.1, of_eventually_filter_lem_45 (h.2.add ((AuxNs803.aux_sym_39 e).comp_tendsto R.tendsto_filter_lem_3)) (fun _ => aux_sym_9130 _)
    (Eventually.of_forall fun p => le_trans ?_ ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_iUnion_fintype_le _))))⟩
  refine measureReal_mono fun ω ⟨α, hα⟩ => ?_
  by_cases hz : Z α p.1 ω = Z' α p.1 ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨α, hz⟩)

theorem aux_sym_7357.aux_sym_4519 {Z : σ → auxDef_6683} {E} (h : R.aux_sym_7357 Z E) {α γ : σ} (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283}
    (hβ : R.AuxNs408 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.aux_sym_7357 (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have e := of_zmod_eventually_lem (Z' := Function.update Z α (β • Z α + χ • Z γ)) h
    (fun p => auxDef_6973 α γ (β p.1 : ZMod ((p.2 : ℕ) ^ R.n)) (χ p.1))
    ((zmod_eventually_of_filter_lem hβ h0).mono fun p hp => aux_surjective_lem_35 aux_sym_8036 hp _) fun p ω => by
      funext δ; by_cases hδ : δ = α <;> simp [auxDef_6973, hδ]
  convert e using 2 with p
  funext δ ω
  by_cases hδ : δ = α <;> simp [auxDef_6973, hδ]

end AuxNs1163

theorem AuxNs212.aux_lem_17768 {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z) : R.AuxNs1924 Z := by
  refine measure_iff_lem.2 (of_eventually_filter_lem_45 ((h.2.2.add (AuxNs803.aux_sym_39 fun (_ : σ) => aux_lem_21035 2)).comp_tendsto
    R.tendsto_filter_lem_3) (fun _ => le_of_measure_lem_10 _ _) ?_)
  filter_upwards [eventually_exp_le_lem, R.tendsto_filter_lem_3.eventually eventually_filter_lt_lem_3,
    eventually_all.2 fun α => R.tendsto_filter_lem_3.eventually (h.2.1 α).1] with p hq aux_sym_5952 hz
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_pow _ _ p.2.2.pos
  refine (measure_le_lem_12 (h.1 · p.1) _ (fun _ => by exact_mod_cast h1) _).trans (add_le_add le_rfl
    ((measure_sum_le_lem (z · p.1) _ fun _ => h1).trans (Finset.sum_le_sum fun α _ =>
      (exp_le_lem_286 _ h1).trans ((div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952).2 ?_))))
  nlinarith [hq.trans (Real.exp_le_exp.2 (hz α))]

theorem AuxNs1924.comp {Z : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.AuxNs1924 (Z ∘ e) := by
  refine of_eventually_filter_lem_45 h (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [prime_eventually_lem_2] with p hp
  have := aux_lem_26072 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := le_of_measurable_measure_lem_6 (aux_sym_1256.Loc.aux_decl_151 fun α => (l α p.1).comp (· % (p.2 : ℤ) ^ R.n))
    (fun x b => x (e b)) (Measure.pi fun _ => measureDef_15 ((p.2 : ℤ) ^ R.n))
  rwa [measure_eq_lem_5] at h'

theorem AuxNs1924.aux_lem_19118 {Z Z' : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i))
    (l' : ∀ α i, Loc (Z' α i)) (hl : R.AuxNs2429 Z Z') : R.AuxNs1924 Z' := by
  refine of_eventually_filter_lem_45 ((IsBigO.comp_tendsto hl.symm R.tendsto_filter_lem_16).add h) (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [prime_eventually_lem_2] with p hp
  have := aux_lem_26072 (u := (p.2 : ℤ) ^ R.n) (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
  have h' := le_of_measurable_measure_lem_6 (aux_sym_1256.Loc.aux_decl_151 (l' · p.1)) (fun x α => x α % (p.2 : ℤ) ^ R.n)
    (aux_sym_7730.map fun ω α => Z α p.1 ω)
  rw [eq_of_measurable_lem (aux_sym_1256.Loc.aux_decl_151 (l · p.1))] at h'
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add h' le_rfl)

theorem AuxNs1924.aux_sym_4519 [DecidableEq σ] {Z : σ → auxDef_6683} (h : R.AuxNs1924 Z) (l : ∀ α i, Loc (Z α i))
    {α γ : σ} (aux_sym_8036 : α ≠ γ) {β χ : auxDef_283} (hβ : R.AuxNs408 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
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
