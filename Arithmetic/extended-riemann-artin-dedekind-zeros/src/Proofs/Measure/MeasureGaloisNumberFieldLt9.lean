module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldEq95
public import Proofs.Measure.MeasureGaloisNumberFieldLe39
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Metric.ZmodDistLogLe8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248.AuxNs3431
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lt_lem_622 {E : AuxNs3964 L} (F : E.AuxNs6642) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : 0 < (E.aux_sym_7328 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.aux_sym_5094; omega) hm
  show F.i < F.i + (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem aux_le_lem_5603 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, ∀ j : Fin F.M,
      aux_sym_2804 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        aux_sym_6129 (E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := AuxNs6324.aux_lem_3488 (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.aux_sym_2847 := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.fld_1701
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : aux_sym_10207.aux_sym_7570 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : AuxNs2909 (fun ω k' => F.aux_sym_2741 k' ω) :=
    aux_sym_1069.aux_sym_10511 (E := F.X) (E' := fun ω k' => F.aux_sym_2741 k' ω) F.aux_sym_4795
  have h_step_22776 : AuxNs2909 (F.aux_sym_2741 j) := ((aux_iff_lem_1763 (E := F.aux_sym_2741)).mp hXs).1 j
  have aux_sym_939 : ∀ a : aux_sym_4209 L, aux_sym_4209.aux_sym_7508 E.g F.m a → aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h⟩
  set a' : aux_sym_4209 L := E.aux_sym_205 (aux_sym_7240 F.V.1 F.V.2 F.r) with ha'
  have h_step_54922 : aux_sym_4209.aux_sym_7508 E.g F.m a' := AuxNs3630.aux_sym_7704 E fun τ' j' => by
    simp only [aux_sym_7240]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := aux_lt_lem_622 F
    funext τ' k' μ
    simp only [AuxNs6642.s, AuxNs6642.y, ha', AuxNs3964.aux_sym_205, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [aux_sym_7240]
    split_ifs <;> simp_all <;> omega
  have h_step_4636 := aux_sym_939 _ (AuxNs6324.aux_sym_2173 F)
  have h_step_31216 := aux_sym_939 _ h_step_54922
  have hTs : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (F.y + a') := hsum ▸ aux_sym_939 _ (AuxNs6324.aux_lem_33306 F)
  set u := E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j) with hu
  set v := E.ℛ.aux_sym_3555 a' F.q₁ (F.aux_sym_2741 j) with aux_sym_6589
  set s' := E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact aux_sym_10207.AuxNs205.dist_le_lem_327 E.ℛ (by omega) h_step_4636 h_step_31216 hTs hq₁ h_step_22776
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 u v :=
    aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ (by omega) h_step_4636 h_step_31216 hq₁ hq₁ h_step_22776 h_step_22776
  have aux_sym_903 := aux_lem_27896 u u v
  have aux_sym_6294 := aux_sym_2604 u
  have hlip := dist_le_lem_5 u (u ⊞₂ v) s'
  have h_step_36865 : aux_sym_2804 u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    aux_sym_10207.AuxNs205.card_le_lem_167 E.ℛ (by omega) (by omega) h_step_4636 hq₁ h_step_22776
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have h_step_29461 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.aux_sym_10850
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have aux_sym_1930 : 0 ≤ aux_sym_2804 u := aux_sym_6881 u
  have h_step_13830 : aux_sym_2804 u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : aux_sym_2804 u ^ 2 ≤ 2 * E.sc.T ^ 2 := h_step_36865.trans (by nlinarith [h_step_29461, hZT])
    nlinarith
  have h_step_37854 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have aux_sym_2708 : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h_step_45489 : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ h_step_45489]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.aux_sym_2847 := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h_step_37854) h1 h_step_45489.le (mul_nonneg h_step_37854 (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.aux_sym_2847 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have aux_sym_8200 : aux_sym_2804 u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul h_step_13830 hd dist_nonneg (by positivity)
  linarith

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4248.AuxNs3431

end
