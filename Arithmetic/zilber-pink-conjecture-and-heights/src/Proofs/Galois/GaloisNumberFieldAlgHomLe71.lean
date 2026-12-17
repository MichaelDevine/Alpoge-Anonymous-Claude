module
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Measure.MeasureGaloisNumberFieldLe305

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem card_sum_le_of_log_lem (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, AuxNs2909 (Y' α))
    (W : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.h * ST.D α)) (B : aux_sym_788) (hB : B.Is W) :
    -(∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2)) ≤
      aux_sym_6129 (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y') (B.aux_sym_191 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.fld_2271.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.aux_sym_9065 ≤ ST.aux_sym_5316.T := by
    have h_step_42554 : w.aux_sym_9065 ^ 10 ≤ sc.T ^ 3 := ST.aux_sym_8970.2.2.2.2 ▸ ST.aux_sym_9102.2.2.2
    rw [ST.fld_1516.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have h_step_44630 : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.aux_sym_9065 ^ 10 := pow_lt_pow_left₀ hlt h_step_44630 (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.aux_sym_353 := hB
  have htop : B.top w.W = aux_sym_9505 w.W W := by
    rw [aux_sym_788.top, aux_sym_9505, hk]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.fld_813 α
    have aux_sym_5417 := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left aux_sym_5417 hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, aux_sym_8728 w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have h_step_12852 : aux_sym_2804 (B.top w.W) ^ 2 ≤ ST.aux_sym_5316.T ^ 2 := by
    rw [htop, aux_eq_lem_12804 hB.aux_decl_367, ST.fld_1516.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, aux_sym_8728 w.D (ST.h * ST.D α))) := log_card_le_lem_38 hB.aux_decl_367
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.card_sum_le_of_nnreal_lem_4 ST.aux_sym_1681 hc hs' Y' hY' B h_step_12852
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * integralNnrealFinsetDef_3 ST.aux_sym_5316.n
        (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.fld_1516.2.1]
  have aux_sym_755 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2) := by
    rw [ST.fld_1516.2.2.2.2]; ring
  rw [hsum, aux_sym_755] at key
  linarith

end aux_sym_9833.Field.AuxNs305
