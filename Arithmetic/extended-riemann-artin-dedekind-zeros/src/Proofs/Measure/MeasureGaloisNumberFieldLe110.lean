module

public import Proofs.Measure.MeasureGaloisNumberField89

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem le_of_nnreal_lem_25 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} {S : AuxNs2966 h c p} {𝒢 : Set (h.W.M.F × h.W.M.F)}
    {A : ℝ≥0} {ρ γ : ℝ} (hI : Indep S 𝒢 A ρ γ) (z : h.W.M.F) (hz : aux_sym_270 h.toExt ρ z) (r : ℕ)
    (y u w : ℕ → h.W.M.F) (pt : ℕ → S.X) (h_step_241 : ∀ j < r, (y j, u j) ∈ 𝒢)
    (hw : ∀ j < r, aux_sym_270 h.toExt ρ (w j)) (hap : ∀ j < r, AuxNs2807 h.toExt {u j} {z, w j})
    (h0 : ∀ j < r, pt j = S.aux_sym_344 (A • (u j ⊞₂ w j))) (h1 : ∀ j < r, pt (j + 1) = S.aux_sym_344 (A • w j)) :
    S.b z (pt 0) - r * ((A : ℝ) * γ) ≤ S.b z (pt r) := by
  have key : ∀ n, n ≤ r → S.b z (pt 0) - n * ((A : ℝ) * γ) ≤ S.b z (pt n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < r := hn
      have ih' := ih hlt.le
      have hd := hI.drop (y n) (u n) (h_step_241 n hlt) z (w n) hz (hw n hlt) (hap n hlt)
      rw [← h0 n hlt, ← h1 n hlt] at hd
      push_cast
      calc S.b z (pt 0) - ((n : ℝ) + 1) * ((A : ℝ) * γ)
          = (S.b z (pt 0) - n * ((A : ℝ) * γ)) - (A : ℝ) * γ := by ring
        _ ≤ S.b z (pt n) - (A : ℝ) * γ := sub_le_sub_right ih' _
        _ ≤ S.b z (pt (n + 1)) := sub_le_comm.mp (abs_sub_le_iff.mp hd).1
  exact key r le_rfl

theorem aux_le_lem_7069 (k : ℕ) (E : AuxNs3964 L) (hE : E.AuxNs149 (k + 2)) (r : ℕ) (hr : (r : ℝ) ≤ E.Z) :
    (r : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  obtain ⟨-, hZT, hγ⟩ := hE
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_5944
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hβ := E.g.fld_2271
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_1054).le
  have h_step_35489 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := le_trans hZT (le_self_pow₀ hT (by omega))
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := le_trans hγ (inv_anti₀ (pow_pos h_step_1054 _) h_step_35489)
  rw [hA]
  calc (r : ℝ) * (E.g.β * E.Z * E.γ) ≤ E.Z * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        have h_step_4118 : 0 ≤ E.g.β * E.Z := (mul_pos hβ h_step_1054).le
        exact mul_le_mul hr (mul_le_mul_of_nonneg_left hγ' h_step_4118) (mul_nonneg h_step_4118 E.fld_329.le) h_step_1054.le
    _ = E.g.β * (E.Z ^ k)⁻¹ := by
        field_simp
        ring

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end
