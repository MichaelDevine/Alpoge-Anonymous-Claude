module

public import Proofs.Measure.MeasureGaloisNumberFieldLe113
public import Proofs.Measure.MeasureGaloisNumberFieldLe263
public import Proofs.Measure.MeasureGaloisNumberFieldEq73
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero30
public import Proofs.Measure.MeasureGaloisNumberFieldIff4
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLt
public import Proofs.Measure.MeasureGaloisNumberFieldLe235

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open MeasureGaloisNs27 AuxNs6642

theorem aux_le_lem_4165 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.auxDef_4623 F.p) - E.S.b F.aux_sym_7479 (E.auxDef_4623 F.p) ≤
        E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact aux_le_lem_8692

set_option maxHeartbeats 800000 in
theorem sqrt_le_lem_62 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.aux_sym_4298 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 F.aux_sym_4298 * aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := aux_le_lem_4165 hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := aux_le_lem_4472 hH (2 * k + 21) (k + 3)
  obtain ⟨aux_sym_10146, h3⟩ := aux_le_lem_692 hH (2 * k + 21) (k + 3)
  obtain ⟨aux_sym_10046, h4⟩ := aux_sym_296 hH (k + 3)
  obtain ⟨aux_sym_4544, h5⟩ := dist_eq_zero_lem_10 hH (2 * k + 21) (3 * k + 26)
  obtain ⟨aux_sym_4986, h_step_21241⟩ := aux_le_lem_4152 hH (2 * k + 21) (2 * k + 18)
  obtain ⟨aux_sym_9575, h_step_256⟩ := AuxNs2230.aux_exists_lem_138 (L := L)
  obtain ⟨aux_sym_6475, h_step_42554⟩ := aux_le_lem_8427 (L := L)
  obtain ⟨aux_sym_7589, h_step_11541⟩ := card_le_lem_311 (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_4986 + aux_sym_9575 + aux_sym_6475 + aux_sym_7589, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_4986 + aux_sym_9575 + aux_sym_6475 + aux_sym_7589 → E.AuxNs149 c' := fun c' h => hE.mono h
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_14199 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_step_14199.ne'
  have h_step_45489 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_step_14199 n
  have h_step_12450 : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (h_step_45489 n)
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_14199).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (h_step_12450 k)).le
  have aux_sym_7333 : (0 : ℝ) < F.M := by have := F.aux_sym_4649; positivity
  have h_step_17919 : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (aux_sym_3104 (E := F.X) (E' := fun ω k => F.aux_sym_2741 k ω)).1 F.aux_sym_4795
  obtain ⟨h_step_6856, -⟩ := (aux_iff_lem_1763 (E := F.aux_sym_2741)).1 hXs
  obtain ⟨aux_sym_10730, h_step_46360, -, -, aux_sym_3081⟩ := h_step_256 E (hO aux_sym_9575 (by omega)) F
  have h_step_44705 : aux_sym_2804 F.aux_sym_4298 ≤ E.Z :=
    MeasureGaloisNs27.aux_le_lem_10585 (aux_sym_6881 _) h_step_14199.le (h_step_42554 E (hO aux_sym_6475 (by omega)) F.m F.q F.y F.X aux_sym_10730 hX)
  have h_step_52317 : F.aux_decl_458 ^ 2 ≤ E.Z ^ 2 := h_step_42554 E (hO aux_sym_6475 (by omega)) F.m F.q F.c F.X aux_sym_3081 hX
  have aux_sym_3988 : aux_sym_2804 F.aux_sym_7479 ≤ E.Z ^ (2 * k + 22) := by
    have h := h_step_11541 E (hO aux_sym_7589 (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.aux_sym_2741
      (by simpa using h_step_17919) (fun _ => h_step_46360) h_step_6856
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, h_step_51305⟩ := h5 E (hO aux_sym_4544 (by omega)) F h_step_17919
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have h_step_11575 : F.aux_decl_458 ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul h_step_52317 (inv_anti₀ (h_step_45489 _) hM1) (inv_nonneg.2 aux_sym_7333.le) (sq_nonneg _)
  have h_step_11499 := h_step_21241 E (hO aux_sym_4986 (by omega)) F h_step_17919
  have aux_sym_10051 : aux_sym_2804 F.aux_sym_1951 ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine MeasureGaloisNs27.aux_le_lem_10585 (aux_sym_6881 _) (mul_pos two_pos (h_step_12450 _)).le ?_
    rw [mul_pow, hV]
    nlinarith [h_step_12450 (2 * k + 18)]
  have h_step_12209 : (E.A : ℝ) * aux_sym_2804 F.aux_sym_1951 ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * aux_sym_2804 F.aux_sym_1951 ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left aux_sym_10051 (mul_pos hβ h_step_14199).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have h_step_2971 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have h_step_23481 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [h_step_23481] at hD
  have h_step_14568 : dist F.aux_sym_2528 (E.auxDef_4623 F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.aux_sym_2528 F.x' (E.auxDef_4623 F.p)
    have h' := F.dist_le_lem_215
    linarith
  have h_step_14510 : E.S.aux_sym_10069 (E.auxDef_4623 F.p) = 0 := aux_eq_zero_lem_954 _
  have h_step_17334 : E.S.aux_sym_10069 F.x' = 0 := aux_eq_zero_lem_954 _
  have h_step_38425 : E.S.aux_sym_10069 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) = 0 := aux_eq_zero_lem_954 _
  have h_step_22836 : E.S.aux_sym_10069 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X)) = 0 :=
    (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.finsetDef_11 F.σ F.r F.X) (E.finsetDef_11 F.σ F.r F.X)).2.1
  have aux_sym_2202 : dist (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO aux_sym_10046 (by omega)) F.m F.r F.q F.σ F.X F.fld_1701 F.r_le F.fld_90 F.m_le_n F.fld_670 F.fld_1136 F.fld_2615
      F.fld_1537 F.fld_1931 F.adm F.side F.aux_sym_2672 hX
  have ha := (le_abs_self _).trans (MeasureGaloisNs27.aux_sym_2541 F.aux_sym_4298 h_step_22836 h_step_38425)
  have aux_sym_918 : aux_sym_2804 F.aux_sym_4298 * dist (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X)) (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) ≤
      aux_sym_2804 F.aux_sym_4298 * ((Real.sqrt E.N₁)⁻¹ * aux_sym_2804 (E.finsetDef_11 F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← h_step_2971, dist_comm]; exact mul_le_mul_of_nonneg_left aux_sym_2202 (aux_sym_6881 _)
  have aux_sym_8976 : ∀ j, E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) + (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.aux_sym_9900 j) := fun j => h2 E (hO c2 (by omega)) F h_step_17919 j
  haveI : Nonempty E.S.aux_sym_195.T.toAuxStruct262.X := ⟨E.S.aux_sym_344 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ aux_sym_7333.ne'
  have aux_sym_5952 := aux_sym_141.AuxNs3382.sum_le_of_finset_lem_7 E.S.aux_sym_195 F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.aux_sym_9900 (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) + (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.aux_sym_2528 := by
    refine le_trans ?_ aux_sym_5952
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) + (E.A : ℝ) * aux_sym_2804 F.aux_sym_7479 ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (aux_sym_8976 j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.dist_le_lem_95 h_step_51305 h_step_14510)
  have h_step_44035 := (le_abs_self _).trans (MeasureGaloisNs27.aux_sym_2541 F.aux_sym_7479 h_step_51305 h_step_17334)
  have h_step_18935 := h3 E (hO aux_sym_10146 (by omega)) F h_step_17919
  have h_step_14762 := h1 E (hO c1 (by omega)) F h_step_17919
  have aux_sym_2948 : aux_sym_2804 F.aux_sym_4298 * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right h_step_44705 (mul_nonneg he0 (h_step_12450 3).le)
  have aux_sym_3199 := mul_le_mul h_step_44705 h_step_14568 dist_nonneg h_step_14199.le
  have aux_sym_7320 := mul_le_mul aux_sym_3988 hD dist_nonneg (h_step_45489 _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have aux_sym_6544 : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (MeasureGaloisNs27.aux_le_lem_18 aux_sym_1266 (by omega : 3 ≤ 2 * k + 26)) h_step_14199.le).trans n1.le
  have aux_sym_1186 : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (MeasureGaloisNs27.aux_le_lem_18 aux_sym_1266 (by norm_num : 3 ≤ 8)) h_step_14199.le).trans n1.le
  have aux_sym_9071 : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (h_step_45489 _).ne', one_mul]
    exact MeasureGaloisNs27.aux_le_lem_18 aux_sym_1266 (by norm_num)
  have aux_sym_9878 : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := MeasureGaloisNs27.aux_le_lem_18 aux_sym_1266 (by norm_num)
  have h_step_41461 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have aux_sym_4884 := mul_le_mul_of_nonneg_left n1.le he0
  have aux_sym_6486 := mul_le_mul_of_nonneg_left aux_sym_6544 he0
  have aux_sym_10036 := mul_le_mul_of_nonneg_left aux_sym_1186 he0
  have aux_sym_3210 := mul_le_mul_of_nonneg_left aux_sym_9071 he0
  have aux_sym_9690 := mul_le_mul_of_nonneg_left aux_sym_9878 he0
  have aux_sym_787 := mul_le_mul_of_nonneg_left h_step_41461 he0
  linarith [ha, hb, hc3, h_step_44035, h_step_18935, h_step_14762, aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_4884, aux_sym_6486, aux_sym_10036, aux_sym_3210, aux_sym_9690, aux_sym_787, h_step_2971]

end aux_sym_10207.AuxNs3964

end
