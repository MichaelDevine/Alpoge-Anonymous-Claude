module

public import Proofs.Measure.MeasureGaloisNumberField39
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs6032
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_8646 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ aux_sym_6129 F.B (AuxNs2213.finsetDef_158 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have h_step_35869 : E.AuxNs149 c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.aux_sym_2847 := (le_max_right _ _).trans hE.1
  have aux_sym_5944 := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) aux_sym_5944
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (le_max_right c₀ 3)).trans hE.2.1
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h := F.X.aux_lem_18355 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → aux_sym_8728 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+
        aux_sym_8728 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => aux_sym_8728 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact AuxNs2909.comp h (aux_lem_30302 g hg)
  have hU : ∀ j : Fin F.S.r, AuxNs2909 (fun ω => F.X.U ω j) := by
    intro j
    let f : aux_sym_8728 E.w.D F.S.Ω × aux_sym_8728 E.w.D F.S.aux_sym_2654 × ((j : Fin F.S.r) → aux_sym_8728 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → aux_sym_8728 E.w.D F.S.aux_sym_3030) →+ aux_sym_8728 E.w.D F.S.aux_sym_3030 :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => aux_sym_8728 E.w.D F.S.aux_sym_3030) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact AuxNs2909.comp F.X.aux_sym_4795 (aux_lem_30302 f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.aux_sym_10850
  have h_step_42762 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_step_55398 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_step_1054
  have h_step_38269 : (F.S.aux_sym_3030 : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.aux_sym_3030 ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.aux_sym_2393
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have h_step_24287 : (Fintype.card E.w.D : ℝ) * Real.log F.S.aux_sym_3030 ≤ E.Z ^ 6 := by
    have h_step_29989 : (0 : ℝ) < F.S.aux_sym_3030 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.aux_sym_3030 ≤ Real.log (E.top : ℝ) := Real.log_le_log h_step_29989 h_step_38269
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_step_26212 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.aux_sym_3030
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_step_42762 (mul_nonneg hD0 h_step_26212) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_step_55398 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ aux_sym_1266 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_step_47160 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_step_1054.le 3) hZT 2
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hcR
  have h_step_32598 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have h_step_5967 : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact aux_sym_10207.AuxNs205.aux_le_lem_8864 E.ℛ hc1 h_step_32598 F.aux_sym_10919.2.2.2.2 h_step_54353 (hU j).1 h_step_5967
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_step_35869
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_step_12338 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * aux_sym_6129 F.B (aux_sym_9505 E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.fld_1136 j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ aux_sym_6129 F.B (aux_sym_9505 E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have aux_sym_838 := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold aux_sym_10207.AuxNs3964.AuxNs2213.finsetDef_158
  refine le_trans ?_ (aux_sym_10207.AuxNs3964.AuxNs17.sum_le_of_finset_lem_24 Finset.univ _ F.B)
  simp only [aux_sym_4249.aux_sym_10020.eq_of_nnreal_lem_359]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.fld_2145
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => h_step_12338 j

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs6032

end
