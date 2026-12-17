module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Measure.MeasureNumberFieldEnnrealEq2
public import Proofs.Measure.MeasureGaloisNumberFieldLe370
public import Proofs.Measure.MeasureGaloisNumberField369
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero62
public import Proofs.Measure.MeasureGaloisNumberFieldLe308
public import Proofs.Measure.MeasureGaloisNumberFieldEq159

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def aux_sym_1745 (c : ℝ) {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ) : ℝ :=
  c * ((E.aux_sym_5734 : ℝ) + 1) * (∑ v, h.aux_decl_136 (E.z v) +
    ((E.aux_sym_5734 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)) + ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp)

theorem number_field_finset_ne_zero_lem_2 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → aux_sym_360 L → ℝ, ∀ j < 2 * E.aux_sym_5734, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (aux_sym_360 L), ∑ q ∈ s, ε j q * h.logCardDef_9 q ≤ aux_sym_1745 h c E Hp) ∧
      -h.auxDef_6549 ((E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))).step (E.aux_sym_5734 - j)) ≤ aux_sym_1745 h c E Hp ∧
      ∀ (q : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res q.1.P).M k), E.AuxNs3959 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        AuxStruct315.aux_decl_247 ((h.res q).red ((E.aux_sym_228.aux_sym_347 ((p.1 : L), (p.2 : L))).step (E.aux_sym_5734 - j)))
          ((E'.aux_sym_228.aux_sym_347 (q.1.ι p.1, q.1.ι p.2)).step (E.aux_sym_5734 - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := AuxNs1161.aux_le_lem_8396 h
  obtain ⟨c2, aux_sym_514, H2⟩ := AuxNs1161.aux_le_lem_3322 h
  obtain ⟨aux_sym_10146, hc3, aux_sym_5587⟩ := AuxNs1161.aux_le_lem_1720 h
  obtain ⟨aux_sym_10046, h_step_8279, aux_sym_9345⟩ := AuxNs1161.number_field_ne_zero_lem_2 h
  obtain ⟨aux_sym_4544, h_step_21260, aux_sym_7683⟩ := AuxNs1161.aux_sym_6813 h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := aux_sym_7683 E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have aux_sym_5187 : j + 1 ≤ 2 * E.aux_sym_5734 := by omega
  obtain ⟨hε0, h_step_18803, h_step_40268⟩ := hε (j + 1) he1 aux_sym_5187
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have aux_sym_5024 := AuxNs1161.aux_eq_lem_2236 E.toAuxStruct29 hq j
  have hlb : ∀ c, aux_sym_1745 h c E Hp = AuxNs1161.logSumDef_30 h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (h_step_18803 s).trans (AuxNs1161.aux_le_lem_2863 h ?_ E hHp)
    linarith
  · rw [aux_sym_5024, hlb]
    have g1 := H1 E (j + 1) he1 aux_sym_5187
    have g2 := H2 E (j + 1) he1 aux_sym_5187
    have aux_sym_8244 := aux_sym_5587 E (j + 1) he1 aux_sym_5187
    have aux_sym_10718 := aux_sym_9345 E p Hp hp hHp hp1 hp2 (j + 1) he1 aux_sym_5187
    have aux_sym_6691 := AuxNs1161.aux_le_lem_828 h aux_sym_514 E hHp
    have aux_sym_5404 := AuxNs1161.aux_le_lem_828 h hc3 E hHp
    have aux_sym_8407 := AuxNs1161.aux_le_lem_6570 h (c := c1) E hHp
    have h_step_10213 : (0 : ℝ) ≤ 2 * (E.aux_sym_5734 : ℝ) + 1 := by positivity
    have aux_sym_5354 : (2 * (E.aux_sym_5734 : ℝ) + 1) * -h.auxDef_6549 (E.aux_decl_973 (j + 1)) ≤ (2 * (E.aux_sym_5734 : ℝ) + 1) * AuxNs1161.logSumDef_3 h c1 E :=
      mul_le_mul_of_nonneg_left g1 h_step_10213
    have hsum : AuxNs1161.logSumDef_30 h (2 * max 1 c1) E Hp + AuxNs1161.logSumDef_30 h c2 E Hp + AuxNs1161.logSumDef_30 h aux_sym_10146 E Hp +
        AuxNs1161.logSumDef_30 h aux_sym_10046 E Hp + AuxNs1161.logSumDef_30 h aux_sym_4544 E Hp =
        AuxNs1161.logSumDef_30 h (2 * max 1 c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544) E Hp := by
      simp only [AuxNs1161.aux_eq_lem_7990]
    have aux_sym_7089 : 0 ≤ AuxNs1161.logSumDef_30 h aux_sym_4544 E Hp := by
      rw [AuxNs1161.aux_eq_lem_16254]
      have := AuxNs1161.aux_le_lem_6319 h E hHp
      have : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have h_step_14898 : E'.aux_sym_5734 = E.aux_sym_5734 := by
      unfold aux_sym_10033.AuxStruct29.aux_sym_5734
      rw [hE.2.2]
    have h_step_8220 := AuxNs1161.aux_eq_lem_2236 E' hq' j
    rw [h_step_14898] at h_step_8220
    rw [aux_sym_5024, h_step_8220]
    exact h_step_40268 q E' hE hq'

end aux_sym_9833.Field.AuxNs4978
