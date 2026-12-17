module

public import Proofs.Measure.MeasureCoprimeTendstoDefs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs5060

variable {R : AuxNs6363} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev aux_sym_1782 (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (aux_sym_8036 : α ≠ γ) : Unit ⊕ Unit ⊕ aux_sym_1782 α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, aux_sym_8036.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', aux_sym_8036.symm]

omit [Fintype σ] in
theorem aux_lem_7472 {β : Type} (aux_sym_8036 : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : aux_sym_1782 α γ => f δ) ∘ (split aux_sym_8036).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split aux_sym_8036).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, aux_sym_8036.symm]

theorem sum_lem_213 (aux_sym_8036 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have aux_sym_805 : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, aux_sym_8036, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne aux_sym_8036.symm, Function.update_self, aux_sym_8036.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [aux_sym_805, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem of_eventually_filter_lem_42 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.aux_decl_53 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.AuxNs2477 fun i => z α i + Real.log (u i)) :
    R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, aux_sym_5944.2.1 γ, h2⟩
  convert aux_sym_5944.comp (split aux_sym_8036).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl

theorem of_eventually_filter_lem_3 {w w' y : ℕ → ℝ} (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.AuxNs2477 y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀

theorem of_eventually_filter_lem_17 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {χ : auxDef_283}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.AuxNs212 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (AuxNs6363.of_exp_lem_6 aux_sym_5944 α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ aux_sym_8036.symm)) ⟨1, ?_⟩).1
  refine AuxNs6363.AuxNs803.mono' (aux_sym_5944.aux_sym_10048 γ).aux_sym_277 (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ aux_sym_5952, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg aux_sym_5952.le (abs_nonneg (χ i : ℝ)))
  linarith

end aux_sym_4249.AuxNs1028.AuxNs5060
