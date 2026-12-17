module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureIntegrableIntegralEq42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.AuxNs5404
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)
theorem aux_le_lem_3119 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, aux_sym_10160⟩, -, h_step_23016⟩ := id ha
  obtain ⟨-, -, h_step_50292⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  obtain ⟨P, h_step_32314, hP⟩ := AuxNs26.AuxNs6603.exists (AuxStruct286.depth sc m).ω h_step_50292 (by norm_num)
  have h_step_6644 : P ∈ sc.ω.S := h_step_32314
  rw [hn] at hP
  obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P h_step_6644
  have hτ := sc.aux_sym_3445
  have h_step_42058 : w.algHomZmodDef_5 P m (AuxStruct286.depth sc m).τ E (fun _ => w.algHomDef_175 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) ≤ sc.e := hP E h_step_42058
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_6644
  have h_step_14260 := w.aux_sym_345.log_card_le_of_nnreal_lem_3 P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (h_step_23016 p.2).1) (fun p μ _ => (h_step_23016 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have h_step_23599 : aux_sym_2804 (w.aux_sym_27 P (R.aux_sym_3555 a q X)) = aux_sym_2804 (R.aux_sym_3555 a q X) := (w.aux_eq_lem_16468 (hIn h_step_6644) _).2
  have h_step_35581 : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ sc.e + aux_sym_2804 (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) := by
    rw [← h_step_23599]
    calc aux_sym_2804 (w.aux_sym_27 P (R.aux_sym_3555 a q X)) = dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) 0 := rfl
      _ ≤ dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) +
          dist (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + aux_sym_2804 (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hT := sc.aux_sym_5686
  have h_step_6280 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 25 with h | h
    · linarith
    · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_step_7542 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_6644).2
  have h_step_660 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_step_1441 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_43370
  have h_step_23570 : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' h_step_1441 h_step_660 (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_fld_46
  have aux_sym_7472 : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) h_step_23570 (mul_nonneg (Nat.cast_nonneg _) h_step_660) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact aux_sym_7472
  have hC : aux_sym_2804 (w.aux_sym_345.aux_decl_413 P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := h_step_14260
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.aux_sym_2272]
  linarith

end aux_sym_10207.AuxNs205.AuxNs6105.AuxNs5404
