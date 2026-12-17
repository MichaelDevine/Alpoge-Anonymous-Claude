module

public import Proofs.Measure.MeasureGaloisNumberFieldMem7
public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs4780
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101 aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

theorem card_le_lem_24 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem aux_sym_7105 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.aux_sym_7409]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.aux_sym_7862 P hP).2

theorem aux_le_lem_4303 {m Q : ℕ} (hQ : E.AuxNs421 m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q h_step_2954).trans h
  · exact h.le

theorem log_le_lem_99 {m Q : ℕ} [NeZero Q] (hQ : E.AuxNs421 m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_40429 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := aux_le_lem_4303 E hQ
    unfold AuxNs3964.top at this
    exact_mod_cast this
  have h_step_6634 : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log h_step_17208 h_step_40429
  have h_step_55398 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_step_37881 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_26212 : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left h_step_6634 aux_sym_6653
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (h_step_55398.trans h_step_37881) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem exp_card_le_lem_10 {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.AuxNs421 m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (auxDef_5664 E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : aux_sym_1782 x y, (Fintype.card (aux_sym_8728 E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine exp_card_le_of_log_lem_3 ?_
    rw [he]
    exact log_le_lem_99 E hQ
  have h_step_12352 : (Fintype.card (aux_sym_1782 x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : aux_sym_1782 x y, (Fintype.card (aux_sym_8728 E.w.D (q γ.1)) : ℝ)) ≤ ∏ h_step_26639 : aux_sym_1782 x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (aux_sym_1782 x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (aux_sym_1782 x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul h_step_12352 (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem aux_le_lem_10248 (j : ℕ) : E.g.β ≤ E.expDef_32 j := by
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  unfold AuxNs3964.expDef_32
  exact le_mul_of_one_le_right h_step_45916.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.fld_2681.le))

theorem aux_le_lem_4251 : 0 < E.auxDef_5233 ∧ E.auxDef_5233 ≤ 1 / 50 := by
  have hη := E.g.fld_2681
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have h_step_28278 := E.fld_1624
  unfold AuxNs3964.auxDef_5233
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem aux_sym_6003 {j₁ : ℕ} (hj : j₁ < E.aux_sym_7328) (hZT : E.Z ≤ E.sc.T) :
    E.expDef_32 j₁ * Real.exp E.auxDef_5233 ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.fld_2681
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have hK : (E.g.K : ℝ) = E.N₁ * E.aux_sym_7328 := by exact_mod_cast E.aux_sym_8422
  have h_step_39851 : (j₁ : ℝ) + 1 ≤ E.aux_sym_7328 := by exact_mod_cast hj
  have aux_sym_6804 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have aux_sym_8385 : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.aux_sym_7328 := by nlinarith
  have aux_sym_4200 : (j₁ : ℝ) * E.N₁ * E.g.η + E.auxDef_5233 ≤ E.g.K * E.g.η := by
    unfold AuxNs3964.auxDef_5233
    rw [hK]
    have := mul_le_mul_of_nonneg_right aux_sym_8385 hη.le
    linarith
  have h_step_2236 : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.aux_sym_4968.trans hZT
  calc E.expDef_32 j₁ * Real.exp E.auxDef_5233 = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.auxDef_5233) := by
        rw [AuxNs3964.expDef_32, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem exp_le_lem_189 {k : ℝ} (hk : 2 ≤ k) : Real.exp E.auxDef_5233 ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_le_lem_4251 E
  have hT := E.sc.aux_sym_5686
  have he := Real.add_one_le_exp (-E.auxDef_5233)
  have hep := Real.exp_pos E.auxDef_5233
  have hmul : Real.exp E.auxDef_5233 * Real.exp (-E.auxDef_5233) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.auxDef_5233 ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end aux_sym_10207.AuxNs4780

end
