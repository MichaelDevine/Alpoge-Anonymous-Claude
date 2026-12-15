module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def ArtinGaloisNs2920 (κ : ℕ) (ω : ConvexMeasureNs10) (g : CoreArithmeticNs2422) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop :=
  ConvexMeasureNs680 κ ω g Lp m h k Y ℓ S G wd ∧ w.ArtinGaloisNs718 ω Y (S ^ κ)⁻¹ ∧ w.artinGaloisDef_1328 ≤ ℓ

variable {w} {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}

private theorem artin_galois_le_lem_1488 (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) :
    ℓ ≤ m ∧ (1 : ℝ) ≤ m ∧ (m : ℝ) ^ 10 ≤ S := by
  have hC := hR.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hC.m_ge
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [hC.prop_fld_920]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [hC.prop_fld_1102] : κ ≠ 0)
    linarith [hC.prop_fld_428, hC.prop_fld_920]
  have h_step_hyp_48100 : (m : ℝ) ^ 10 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [hC.prop_fld_1102])
  exact ⟨hℓ, hm1, h_step_hyp_48100.trans hC.prop_fld_1016⟩

private theorem artin_galois_le_lem_596 (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) : (1 : ℝ) ≤ w.artinGaloisDef_1328 := by
  obtain ⟨_, _, m₀, _, _, h0, hm, _⟩ := hR.2.1
  have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
  linarith

theorem ArtinGaloisNs2920.artin_galois_eq_lem_2404 (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) : w.ConvexMeasureNs2052 ω S G := by
  obtain ⟨hℓ, -, h_step_hyp_48100⟩ := artin_galois_le_lem_1488 hR
  have hc := artin_galois_le_lem_596 hR
  refine ⟨hR.1.artin_galois_eq_lem_2404, hR.2.1.artin_galois_le_lem_506, ?_⟩
  have : w.artinGaloisDef_1328 ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by linarith) (hR.2.2.trans hℓ) 10
  linarith

theorem ArtinGaloisNs2920.mono {κ' : ℕ} (hR : w.ArtinGaloisNs2920 κ' ω g Lp m h k Y ℓ S G wd) (hκ : 10 ≤ κ)
    (hκκ' : κ ≤ κ') : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd := by
  have hS : (100 : ℝ) ≤ S := hR.1.artin_galois_eq_lem_2404.1
  refine ⟨hR.1.mono hκ hκκ', CombinatoricsGraphNs232.ArtinGaloisNs718.mono w ?_ hR.2.1, hR.2.2⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hκκ')

theorem ArtinGaloisNs2920.artin_galois_le_of_card_lem_28 (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) {n q : ℕ}
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd n q) (hd : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    w.ArtinGaloisNs1154 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  obtain ⟨hF, h_dvd_hyp_98⟩ := ConvexMeasureNs1278.artin_galois_le_of_card_lem_28 hR.1 hq ι
  refine ⟨fun α => ⟨?_, (hF α).2⟩, h_dvd_hyp_98⟩
  exact (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg _)).trans hd

theorem ArtinGaloisNs2920.combinatorics_graph_le_lem_22 (hR : w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd) :
    (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ S := by
  obtain ⟨hℓ, hm1, h_step_hyp_48100⟩ := artin_galois_le_lem_1488 hR
  have h_step_hyp_7750 : 0 ≤ ℓ := by linarith [hR.1.prop_fld_920]
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.finrank_card_le_lem_22.trans hR.2.2).trans hℓ
  have h2 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_hyp_7750 hℓ 2
  have h4 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ (m : ℝ) * (m * (m : ℝ) ^ 2) :=
    mul_le_mul hd (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity) (by linarith)
  have h5 : (m : ℝ) * (m * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ 10 := by
    calc (m : ℝ) * (m * (m : ℝ) ^ 2) = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 10 := pow_le_pow_right₀ hm1 (by norm_num)
  linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
