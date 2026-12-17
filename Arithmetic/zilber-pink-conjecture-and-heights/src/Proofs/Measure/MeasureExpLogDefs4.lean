module
public import Proofs.Measure.MeasurableMeasureExp16
public import Proofs.Measure.MeasureLogSqrt24
public import Proofs.Measure.MeasureLogEnnreal
public import Proofs.General.ExpLog5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_9833.AuxNs38

structure AuxNs2226 (κ : ℕ) (ω : AuxNs26) (g : aux_sym_6503) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  aux_sym_2732 : AuxNs6363 ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  fld_1188 : 200 ≤ ℓ
  fld_581 : (200 * ℓ) ^ κ ≤ m
  fld_1405 : 10 ≤ κ
  fld_1307 : (m : ℝ) ^ (40 * κ) ≤ S
  log_fld_50 : Real.log S ≤ ℓ
  log_fld_64 : Real.log G ≤ ℓ
  log_fld_18 : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.AuxNs397 Y (S ^ κ)⁻¹
  fld_68 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  fld_479 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  fld_46 : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  fld_2737 : (S * g.expDef_36 L) ^ κ ≤ g.β
  aux_sym_4204 : S ^ κ ≤ k
  fld_2049 : 2 * (m * wd) ≤ k * g.auxDef_4211 L
  fld_1398 : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.expDef_36 L
  fld_1210 : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.expDef_36 L * g.auxDef_4211 L
  fld_2382 : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  fld_1878 : g.auxDef_4211 L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  fld_1681 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  aux_sym_10029 : (m : ℝ) ^ 6 ≤ 2 ^ h
  aux_sym_4136 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  aux_sym_9473 : 1 ≤ L

theorem AuxNs2226.mono {κ κ' : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    AuxNs2226 κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.fld_1307
  have hpr : (1 : ℝ) ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (by have := g.fld_2681; positivity)
  have aux_sym_6640 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.aux_sym_4204
  have h_step_10953 : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.fld_2737
  have hj1 : (1 : ℝ) ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211
    exact one_le_mul_of_one_le_of_one_le h_step_10953 hpr
  have h_step_36967 : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.fld_1878
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_36967
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.fld_1188]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have h_step_49122 : 0 < S ^ κ := by positivity
  have h_step_12496 := hR.thin
  unfold AuxNs26.AuxNs397 at h_step_12496
  refine
    { aux_sym_2732 := hR.aux_sym_2732
      m_ge := hR.m_ge
      fld_1188 := hR.fld_1188
      fld_581 := (pow_le_pow_right₀ hℓ hκκ').trans hR.fld_581
      fld_1405 := hκ
      fld_1307 := (pow_le_pow_right₀ hm1 (by omega)).trans hR.fld_1307
      log_fld_50 := hR.log_fld_50
      log_fld_64 := hR.log_fld_64
      log_fld_18 := hR.log_fld_18
      thin := ?_
      fld_68 := (pow_le_pow_right₀ hb1 hκκ').trans hR.fld_68
      fld_479 := (pow_le_pow_right₀ hb1 hκκ').trans hR.fld_479
      fld_46 := hR.fld_46
      fld_2737 := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.fld_2737
      aux_sym_4204 := hsk.trans hR.aux_sym_4204
      fld_2049 := hR.fld_2049
      fld_1398 := hR.fld_1398
      fld_1210 := hR.fld_1210
      fld_2382 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le aux_sym_6640 hS1) hκκ') (by positivity)).trans
        hR.fld_2382
      fld_1878 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.fld_1878
      top_le := hR.top_le
      fld_1681 := hR.fld_1681
      aux_sym_10029 := hR.aux_sym_10029
      aux_sym_4136 := hR.aux_sym_4136
      aux_sym_9473 := hR.aux_sym_9473 }
  unfold AuxNs26.AuxNs397
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_12496 P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def AuxNs5372 (κ : ℕ) (ω : AuxNs26) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def auxDef_8941 (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  auxDef_7040 B * aux_sym_10891 (aux_sym_6783 m) * r * wd / (2 * B)

def logFinsetSumDef_17 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (aux_sym_6783 m), Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * auxDef_7040 B *
    AuxNs5789.aux_sym_338 (auxDef_1231 k (auxDef_8941 m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (aux_sym_5742 B) i

end aux_sym_9833
