module
public import Proofs.Measure.MeasureCoprimeTendstoDefs2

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
  rcases eq_or_ne δ α with rfl | h
  · simp [split]
  rcases eq_or_ne δ γ with rfl | h' <;> simp [split, *]

theorem sum_lem_213 (aux_sym_8036 : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have key : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + d * ((if δ = α then m δ else 0) - if δ = γ then m δ else 0) := by
    intro δ
    rcases eq_or_ne δ α with rfl | h
    · simp [aux_sym_8036, hs]
      ring
    rcases eq_or_ne δ γ with rfl | h'
    · simp [h]
      ring
    · simp [h, h', mul_comm]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem of_eventually_filter_lem_42 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.aux_decl_53 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.AuxNs2477 fun i => z α i + Real.log (u i)) :
    R.AuxNs1888 (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : aux_sym_1782 α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun i hi => hi.1, (hu.and h1).mono fun i hi => ⟨hi.1, hi.2.2⟩, hd, aux_sym_5944.2.1 γ, h2⟩
  convert aux_sym_5944.comp (split aux_sym_8036).toEmbedding using 1 <;> funext s <;> rcases s with ⟨⟩ | ⟨⟩ | δ <;> rfl

theorem of_eventually_filter_lem_3 {w w' y : ℕ → ℝ} (hw : R.AuxNs2477 w) (hw' : R.AuxNs2477 w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.AuxNs2477 y := by
  obtain ⟨c, aux_sym_514, hc⟩ := hw.2
  refine ⟨?_, c, aux_sym_514, ?_⟩
  · filter_upwards [hw'.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hc, h] with i h1 h2 using h2.2.trans h1

theorem of_eventually_filter_lem_17 (aux_sym_5944 : R.AuxNs212 Z z) (aux_sym_8036 : α ≠ γ) {χ : auxDef_283}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.AuxNs212 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (AuxNs6363.of_exp_lem_6 aux_sym_5944 α (fun i v => χ i * v γ)
    (fun i v v' aux_sym_6589 => by simp only [aux_sym_6589 γ (Set.mem_compl_singleton_iff.2 aux_sym_8036.symm)]) ⟨1, ?_⟩).1
  refine (aux_sym_5944.aux_sym_10048 γ).aux_sym_277.mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hχ, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Int.cast_mul, abs_mul, one_mul] at hω ⊢
  by_contra hle
  have h2 : |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i) / R.J i := by
    rw [le_div_iff₀ aux_sym_5952]
    linarith
  linarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) (abs_nonneg (χ i : ℝ))]

end aux_sym_4249.AuxNs1028.AuxNs5060
