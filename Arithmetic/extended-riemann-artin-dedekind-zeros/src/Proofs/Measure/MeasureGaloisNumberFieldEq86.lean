module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureZmodFinsetLe2
public import Proofs.Measure.MeasureGaloisNumberField190
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureGaloisNumberFieldLe136

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_65 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]

theorem aux_le_lem_9967 (E : AuxNs3964 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ aux_sym_1266 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem card_le_lem_20 (E : AuxNs3964 L) (hE : E.AuxNs149 1) {m r q : ℕ} (hs : E.AuxNs421 m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hW := E.aux_sym_7415.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have h_step_37521 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ h_step_45884 (by have := hE.1; omega)).trans hW.2.2.2.1
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast h_step_25930
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have h_step_54627 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have h_step_51132 : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have aux_sym_6438 : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_2954 2
    linarith
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_2030 : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have aux_sym_8407 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have aux_sym_6691 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_step_37521 h_step_51132 (by positivity) (le_trans (by positivity) h_step_37521)
    have aux_sym_5404 : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg aux_sym_4786 (by linarith [E.sc.aux_sym_5686] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_step_50477 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have aux_sym_2439 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_step_50477 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ aux_sym_2439]
  have h_step_31128 : 0 ≤ E.sc.τ := le_trans (by positivity) h_step_37521
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem aux_lem_232 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs421 m r (q i)) → E.auxDef_4480 X →
      ∃ aux_sym_2741 : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top, E.auxDef_4480 aux_sym_2741 ∧
        ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r (aux_sym_2741 i) o ≠ E.aux_sym_81 r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have h_step_32667 := aux_le_lem_9967 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : AuxNs2909 (fun o i => X i o) := hX
  obtain ⟨Ê, h_step_53101, h_step_18966⟩ := MeasureZmodNs17.zmod_card_le_lem_4 (E.P ^ r) q X hk hX'
  have h_step_30576 : AuxNs2909 (fun ω => ((fun i => Ê i ω), ())) :=
    aux_sym_1069.aux_lem_17925 h_step_53101 (Equiv.prodPUnit (ι → aux_sym_8728 E.w.D (E.P ^ r))).symm
  obtain ⟨aux_sym_2741, hXs, hres⟩ := MeasureGaloisNs52.aux_lem_20165 E r h_step_32667 Ê (fun _ => ()) h_step_30576
  refine ⟨aux_sym_2741, aux_sym_1069.aux_sym_9113 hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.aux_sym_81 r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (zmod_eq_lem_65 E r (X i) o)
  simp only [h1]
  exact (h_step_18966 i).trans (card_le_lem_20 E hE (hs i))

theorem sum_le_of_matrix_option_lem (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (aux_sym_2741 : Option μ → aux_sym_1797 → aux_sym_8728 E.w.D E.top) (hG : G = 1 ∨ G = matrixOptionDef_8 μ) (hX : E.auxDef_4480 aux_sym_2741) :
    E.auxDef_4480 (fun i ω => ∑ j, G i j • aux_sym_2741 j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.aux_sym_81 r (fun ω => ∑ j, G i j • aux_sym_2741 j ω) = E.matrixSumDef_18 G r aux_sym_2741 i := by
  classical
  let F : (Option μ → aux_sym_8728 E.w.D E.top) →+ (Option μ → aux_sym_8728 E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, AuxNs3964.matrixOptionDef_8, Fintype.sum_option]
      | some k => simp [F, AuxNs3964.matrixOptionDef_8, Fintype.sum_option, ite_smul]
  have hX' : AuxNs2909 (fun o i => aux_sym_2741 i o) := hX
  refine ⟨AuxNs2909.comp hX' (aux_lem_30302 F hF), fun r hr i => ?_⟩
  have h_step_32667 := aux_le_lem_9967 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ h_step_32667
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (o : aux_sym_1797) (j : E.w.D), E.aux_sym_81 r Y o j = g (Y o j) := by
    intro Y o j
    show E.aux_sym_81 r Y o j = ZMod.cast (Y o j)
    rw [zmod_eq_lem_65, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, AuxNs3964.matrixSumDef_18, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end aux_sym_10207.AuxNs3964.AuxNs3630

end
