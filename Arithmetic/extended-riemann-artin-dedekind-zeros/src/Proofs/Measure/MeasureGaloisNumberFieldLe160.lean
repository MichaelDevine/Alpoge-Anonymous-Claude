module
public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureZmodNnrealEq5
public import Proofs.Matrix.MatrixZmodPrimeEq25

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2230
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.AuxNs3204

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2567 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (F : E.AuxNs6642) (j : Fin F.M),
    aux_sym_297 (fun o => E.w.algHomDef_175 1 (aux_sym_9758 F j) o ≠ E.w.algHomDef_175 1 F.X o + (1 : 𝓞 L) * E.w.algHomDef_175 1 (F.aux_sym_2741 j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have aux_sym_2439 : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_38649 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_step_47129 : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.algHomDef_175 1 (aux_sym_9758 F j) o ≠ E.w.algHomDef_175 1 F.X o + (1 : 𝓞 L) * E.w.algHomDef_175 1 (F.aux_sym_2741 j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have aux_sym_6589 : ∀ d, (aux_sym_9758 F j o d).val = (F.X o d).val + (F.aux_sym_2741 j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.aux_sym_2741 j o d)
      simp only [aux_sym_9758, AuxNs3964.aux_sym_10502]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.aux_sym_2741 j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, aux_sym_6589, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 himp).trans ?_
  refine (aux_sym_9833.Field.MatrixZmodNs3.sum_le_lem_240 _ _).trans ?_
  have hUX : AuxNs2909 F.X := aux_sym_9113 (E' := fun ω k => F.aux_sym_2741 k ω) F.aux_sym_4795
  have hd : ∀ d, aux_sym_297 (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have h_step_37235 : AuxNs2909 (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact AuxNs2909.comp hUX (aux_lem_30302 _ hs)
    have := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_37235 (F.q - F.q₁)
    rwa [Nat.sub_sub_self h_step_38649] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.aux_sym_7415.1
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) hcR
  have h_step_6004 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_49283
  have aux_sym_989 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_step_38957
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simp only [AuxNs3964.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.aux_sym_10850
    have aux_sym_5406 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have aux_sym_5944 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_step_14299 : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast aux_sym_2439
  have h_step_54321 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_step_42166
  have h_step_17523 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_step_33477 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have h_step_28292 : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ h_step_14299 (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast h_step_47129
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left h_step_33477 (Nat.cast_nonneg _)
    linarith
  have h_step_47604 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ aux_sym_989.le
    rwa [inv_mul_cancel₀ aux_sym_989.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD h_step_28292 (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h_step_31128 : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right h_step_47604 (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end aux_sym_10207.AuxNs3964.AuxNs2230

end
