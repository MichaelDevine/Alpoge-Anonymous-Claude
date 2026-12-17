module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.General.LogNnrealLe15
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def AuxNs6346 (κ : ℕ) (ω : AuxNs26) (g : aux_sym_6503) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  AuxNs2226 κ ω g Lp m h k Y ℓ S G wd ∧ w.AuxNs1736 ω Y (S ^ κ)⁻¹ ∧ w.aux_sym_9065 ≤ ℓ

variable {w} {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem aux_sym_4744 (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.fld_1188]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.fld_1405] : κ ≠ 0)
    linarith [hC.fld_581, hC.fld_1188]
  have h_step_42554 : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.fld_1405])
  exact ⟨hℓ, hm1, h_step_42554.trans hC.fld_1307⟩

private theorem aux_le_lem_1867 (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.aux_sym_9065 := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem AuxNs6346.aux_sym_2732 (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) : w.AuxNs6363 ω S G := by
  obtain ⟨hℓ, -, h_step_42554⟩ := aux_sym_4744 hR
  have hc := aux_le_lem_1867 hR
  refine ⟨hR.1.aux_sym_2732, hR.2.1.aux_sym_1790, ?_⟩
  have : w.aux_sym_9065 ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem AuxNs6346.mono {κ' : ℕ} (hR : w.AuxNs6346 κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.aux_sym_2732.1
  refine ⟨hR.1.mono hκ hκκ', AuxNs1686.AuxNs1736.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem AuxNs6346.aux_le_lem_10203 (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : AuxNs5372 κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.AuxNs2627 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, h_step_21241⟩ := AuxNs4016.aux_le_lem_10203 hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, h_step_21241⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem AuxNs6346.aux_le_lem_85 (hR : w.AuxNs6346 κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, h_step_42554⟩ := aux_sym_4744 hR
  have h_step_6812 : 0 ≤ ℓ := by linarith [hR.1.fld_1188]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.card_le_lem_138.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
