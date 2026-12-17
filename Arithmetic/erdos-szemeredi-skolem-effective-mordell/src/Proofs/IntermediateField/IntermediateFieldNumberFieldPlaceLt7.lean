module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe26
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq18
public import Proofs.NumberField.NumberFieldPlaceFinrankLe44

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω ψ φ : Type}

theorem AuxNs1083.aux_lt_lem_1198 [Finite ψ] [Finite φ] (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hs : s.AuxNs670)
    (V : AuxNs1083 hT s d Ω) (c : AuxNs4972 s ψ φ) (hp : c.power = s.auxDef_6500)
    (hc : ∀ i, c.lines i = AuxNs3311.auxDef_6876 (c.fld_391 i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).AuxNs6870 c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.aux_lem_28343 hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, h_step_8417, H⟩ := AuxNs4206.place_exp_le_of_finrank_lem_2 (F := fun o => (V.X o).F) (J := V.J) h_step_50015 hT
    (fun o => (V.X o).finrank_eq) V.aux_sym_95 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.cardDef_140) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h_step_52482 : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos h_step_8417 h_step_52482, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have aux_sym_5952 : 1 ≤ V.J o := V.aux_sym_95 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).aux_le_lem_10575
  have h_step_16697 : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self h_step_8417.le hM1
  have aux_sym_5417 : Real.log s.cardDef_140 ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.cardDef_140 ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have h_step_30401 := H o (fun v => .inr ((F o).place_fld_3 v)) (fun w => (F o).fld_1175 w.maximalIdeal)
    (((V.X o).aux_le_lem_6340.trans hlt).trans h_step_16697)
    (fun w z hz => by
      have := hm.place_le_lem_3 (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.le_of_place_lem_64 (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr aux_sym_5417)))
  rw [hm.log_eq_lem_93 (F o)] at h_step_30401
  have h_step_9445 := (F o).aux_sym_5421
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end aux_sym_5167.aux_sym_3096
