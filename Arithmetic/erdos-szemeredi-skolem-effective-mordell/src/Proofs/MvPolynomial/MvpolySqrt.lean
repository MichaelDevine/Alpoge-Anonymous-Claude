module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_31729 (hB : mvpolyPrimeLogDef_8) (hD : mvpolyZmodPrimeDef) (h2 : mvpolyPolyZmodDef_2) (hS : mvpolyZmodPrimeDef_4) (hE : primeDef_175) (h3 : mvpolyPolyZmodDef) : mvpolyPrimeLogDef_13 := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, h_step_44293, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, h_step_44293, ?_⟩
  intro ν hν p hp h_step_5827 h_step_44316 x hx
  have aux_sym_8215 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_52168 : AuxNs712 p a b Φ := hg p hp h_step_5827 (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ h_step_52168 aux_sym_8215
  obtain ⟨Q, E, T, hT, h_step_44532, hiso, h_step_8288, hind, aux_sym_8036⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ h_step_52168 hν h_step_44316 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨aux_sym_240 p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, aux_sym_8036, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ h_step_52168 hν h_step_44316 hT h_step_44532 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ h_step_52168 aux_sym_8215 hr₁ hd₁ hr hd hind)

end aux_sym_5167.AuxNs191.aux_sym_9507
