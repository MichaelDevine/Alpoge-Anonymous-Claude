import Proofs.Measure.MeasureZmodNnreal
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasureLogFinsetEq
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

def expSumDef_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → auxDef_3536) (z : σ → ℝ)
  (π : ℝ), measureDef_6 Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  measureDef_4 Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def auxDef_6429 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (π : ℝ), (∀ α, Loc (Z α)) → measureDef_4 Z (fun _ => q) π →
  ∃ E, AuxNs2068 q Z E π

def zmodFinsetDef : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (I K : Finset aux_sym_247) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) →
  measureDef_4 Z (fun _ => q) π →
  ∃ (E : σ → aux_sym_1797 → ZMod q) (I' : Finset aux_sym_247), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set aux_sym_247) ∪ I')) ∧ AuxNs2068 q Z E π

def zmodDef_216 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p π : ℝ), AuxNs2068 q Z E p → auxDef_8549 Z Z' π →
  AuxNs2068 q Z' E (p + π)

def zmodDef_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ), AuxNs2068 q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : aux_sym_4202, AuxNs2068 q (auxDef_14037 g Z) (fun α => aux_decl_574 g (E α)) p

def zmodDef_85 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ)
  (Y : τ → auxDef_3536) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  AuxNs2068 q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  AuxNs2068 q Y (fun β ω => Φ (fun α => E α ω) β) p

def zmodDef_260 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  AuxNs2068 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  AuxNs2068 q (auxDef_9074 Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def zmodDef_148 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (E' : σ → aux_sym_1797 → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → AuxNs2068 q (auxDef_9074 Z α γ β χ) E' p →
  ∃ E, AuxNs2068 q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def zmodDef_108 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → auxDef_3536) (E : σ → aux_sym_1797 → ZMod q) (p : ℝ), AuxNs2068 q Z E p →
  ∀ e : τ ↪ σ, AuxNs2068 q (Z ∘ e) (E ∘ e) p

def zmodLogDef_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → auxDef_3536) (E E' : σ → aux_sym_1797 → ZMod q) (p p' : ℝ), AuxNs2068 q Z E p → AuxNs2068 q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  aux_sym_1256.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem aux_lem_13402 : expSumDef_3 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (AuxNs594.measure_le_lem_12 hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => aux_decl_805 (z α))).trans (add_le_add ht ?_)
  refine (measure_sum_le_lem z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2, le_refl]
  · exact exp_le_lem_286 (z α) (hQ α)

theorem aux_lem_1246 : auxDef_6429 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := AuxNs594.measure_zmod_le_lem_2 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem aux_lem_18983 : zmodFinsetDef := by
  intro σ _ _ q _ Z I K π aux_sym_5944 hR
  obtain ⟨E₀, J, hd, h_step_35869, aux_sym_5952⟩ := aux_sym_1256.aux_lem_31689 (σ → ZMod q) (I ∪ K)
  have h_step_4989 : DependsOn E₀ ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    (aux_sym_1256.aux_sym_1069.aux_sym_10659 aux_sym_5952).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (aux_sym_5944 α fun i hi => e i (by simp [hi]))
  have aux_sym_8942 : Loc fun ω α => Z α ω % (q : ℤ) :=
    (aux_sym_1256.Loc.aux_decl_151 fun α => ⟨I, aux_sym_5944 α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_35869.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := aux_sym_1256.le_of_finset_lem_128 h_step_4989 hZc
    (ε := aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q)) fun A => by
      rw [← AuxNs594.measure_eq_of_zmod_lem h_step_35869, eq_of_measure_lem_4]
      have h := (abs_sub_le_iff.1 (aux_le_lem_4699 (aux_sym_7730.map fun ω α => ((E₀ ω α).val : ℤ))
        (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_lem_45 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_lem_45 aux_sym_8942) MeasurableSet.of_discrete] at h
      simpa [aux_sym_297] using h
  have aux_sym_6589 := aux_sym_1256.aux_sym_1069.of_finset_lem_187 hg h_step_4989
  refine ⟨fun α ω => aux_decl_574 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (aux_sym_6589 fun i hi => e i (by simpa using hi)) α,
    h_step_35869.aux_decl_574 g, (AuxNs594.aux_le_lem_3747 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem aux_le_lem_7950 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem aux_lem_28465 : zmodDef_216 := by
  intro σ _ _ q _ Z Z' E p π h aux_sym_5944
  refine ⟨h.1, (AuxNs594.aux_le_lem_3747 fun ω ⟨α, hα⟩ => ?_).trans
    ((aux_le_lem_7950 _ _).trans (add_le_add h.2 aux_sym_5944))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem aux_lem_27181 : zmodDef_10 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.aux_decl_574 g, (aux_sym_1256.aux_eq_lem_7317 g hA).le.trans h.2⟩

theorem aux_lem_6226 : zmodDef_85 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs aux_sym_5944
  refine ⟨h.1.comp (aux_sym_1256.aux_lem_30302 Φ hs),
    (AuxNs594.aux_le_lem_3747 fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (aux_sym_5944 ω)) β)

theorem aux_lem_21758 : zmodDef_260 := by
  intro σ _ _ q _ Z E p α γ β χ h aux_sym_8036 hu
  have aux_sym_5944 : ∀ ω, AuxNs594.auxDef_6973 α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (auxDef_9074 Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [AuxNs594.auxDef_6973, auxDef_9074]
    · simp [AuxNs594.auxDef_6973, auxDef_9074, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => AuxNs594.auxDef_6973 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [AuxNs594.auxDef_6973]
    · simp [AuxNs594.auxDef_6973, hδ]
  rw [hE]
  exact aux_lem_6226 q Z E p _ _ h (AuxNs594.aux_surjective_lem_35 aux_sym_8036 hu _) aux_sym_5944

theorem aux_lem_31649 : zmodDef_148 := by
  intro σ _ _ q _ Z E' p α γ β χ aux_sym_8036 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_step_5859 : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have aux_sym_5944 : ∀ ω, AuxNs594.auxDef_6973 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (auxDef_9074 Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [AuxNs594.auxDef_6973, auxDef_9074, Function.update_apply, aux_sym_8036.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [AuxNs594.auxDef_6973, auxDef_9074, hδ]
  refine ⟨fun δ ω => AuxNs594.auxDef_6973 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    aux_lem_6226 q _ E' p Z _ h (AuxNs594.aux_surjective_lem_35 aux_sym_8036 h_step_5859 _) aux_sym_5944, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [AuxNs594.auxDef_6973, Function.update_apply, aux_sym_8036.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [AuxNs594.auxDef_6973, hδ]

theorem aux_lem_13092 : zmodDef_108 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact aux_lem_6226 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem aux_lem_27361 : zmodLogDef_2 := by
  intro σ _ _ q _ Z E E' p p' hE h_step_42058 hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).aux_sym_352 (h_step_42058.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have aux_sym_2300 := aux_sym_1256.log_card_le_lem_33 hloc 0
  rw [ZMod.card] at aux_sym_2300
  set r := aux_sym_297 fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (AuxNs594.aux_le_lem_3747 fun ω hω => ?_).trans
      ((aux_le_lem_7950 _ _).trans (add_le_add hE.2 h_step_42058.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have h_step_24100 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr aux_sym_5417]

end aux_sym_4781
