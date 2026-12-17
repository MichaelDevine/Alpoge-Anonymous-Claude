module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe132

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_435 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁)) → i + E.m₁ < E.aux_sym_7328 → f ≤ r →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i f)) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i f)) q X) * aux_sym_2804 (E.finsetDef_11 σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i f)) q X)
          (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_224 σ r (E.auxDef_12773 (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := sqrt_le_lem_62 hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr h_step_38147 hmn hσ h_step_27709 h_step_41279 hst h_step_26423 hi hf hadm h_step_51285 hq hX
  have h_step_2954 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_14857 : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := h_step_51285.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos h_step_14857 h_step_2954).ne'⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨aux_sym_2741, hXs⟩ := aux_exists_lem_561 (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have h_step_35219 : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have h_step_48525 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.AuxNs6642 :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, aux_sym_2741 := aux_sym_2741,
      q₁_eq := rfl, aux_sym_4649 := hM1, fld_1701 := h1, r_le := hr, fld_90 := h_step_38147, m_le_n := hmn,
      fld_670 := hσ, fld_1136 := h_step_27709, fld_2615 := h_step_41279, fld_1537 := hst, fld_1931 := h_step_26423, aux_sym_5094 := hi, aux_sym_1246 := hf,
      adm := hadm, side := h_step_51285, aux_sym_2672 := hq, aux_sym_4795 := hXs }
  exact hc E hE F (Nat.le_ceil x) h_step_35219

end aux_sym_10207.AuxNs3964

end
