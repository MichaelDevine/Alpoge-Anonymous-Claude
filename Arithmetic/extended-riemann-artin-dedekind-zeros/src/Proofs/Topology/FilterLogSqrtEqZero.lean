module

public import Proofs.General.ExpLogSqrt5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureFilterExp7
public import Proofs.Finset.LogNnrealFinsetLe5
public import Proofs.General.ExpLogSqrt6
public import Proofs.Finset.LogSqrtNnrealEqZero2
public import Proofs.Finset.ExpLogNnrealEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_sqrt_eq_zero_of_filter_lem (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) (hF : aux_sym_10207.Filter.expLogNnrealDef_2) :
    ∃ (h_step_15061 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → AuxNs6111 η f → expDef_78 cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h E ρ o ε U δ : ℝ), AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : AuxNs5245 w sc h η β ⌊cp * m / 2⌋₊ (AuxNs5398 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (auxDef_1510 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * logSumDef_5 η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : auxDef_489 m ⌊cp * m / 2⌋₊ Λ N₁, ZmodDistLogStruct2 w sc (2 ^ eq) ((auxDef_1510 f α).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 S.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (auxDef_489 m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨h_step_33860, hW⟩ := AuxNs1498.log_sqrt_eq_zero_lem_3 hH hT
  refine ⟨h_step_33860, 2, fun ce hce β cp hβ h_step_10953 hcp => ?_⟩
  obtain ⟨aux_sym_4221, h_step_41414, hW⟩ := hW ce hce cp hcp
  obtain ⟨aux_sym_2554, hCf, hN⟩ := AuxNs1498.log_le_lem_386 aux_sym_4221 h_step_41414 cp hcp
  refine ⟨aux_sym_2554, hCf, fun ϑ A₁ aux_sym_4395 hA₁ => ?_⟩
  obtain ⟨aux_sym_3954, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ aux_sym_4395 hA₁ aux_sym_3954 a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η h_step_21851 h_step_29774 n hn1 hn2 m hm1 aux_sym_3668 Λ _ _ _ f e₀ side hΛ h_step_38639 h_step_844 hfm hs1 aux_sym_4074 he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, h_step_39495, h_step_52831, h_step_9651, h_step_42305, hN1, h_step_21100, h_step_5301, h_step_31732, h_step_21195, h_step_34002, hN⟩ :=
    hN x hx η h_step_21851 h_step_29774 n hn1 hn2 m hm1 aux_sym_3668 (Fintype.card Λ) Fintype.card_pos hΛ side hs1 aux_sym_4074
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, h_step_21100, h_step_5301, h_step_31732, h_step_21195, h_step_34002, ?_⟩
  intro w sc h E ρ o ε U δ hS hn h_step_4308 hE hρ aux_sym_8118 aux_sym_3777 h_step_6475 ho hε0 hε aux_sym_6035 _ h_step_37007
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.aux_sym_5686 hS.fld_2143 (log_le_lem_211 hS (by linarith)) hS.log_fld_51 (AuxNs1498.aux_le_lem_8799 hS) h_step_4308 hE hρ
    h_step_6475 ho hε0 hε aux_sym_6035 aux_sym_8118 aux_sym_3777
  exact hW c aux_sym_2554 A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' h_step_39495 h_step_52831 h_step_9651 h_step_42305 w sc h E ρ o ε U δ hcc hS
    hn hβ h_step_10953 h_step_38639 h_step_844 hfm he₀ h_step_4308 hε0 aux_sym_6035 h_step_6475 hnum h_step_37007

end aux_sym_10207.AuxNs259
