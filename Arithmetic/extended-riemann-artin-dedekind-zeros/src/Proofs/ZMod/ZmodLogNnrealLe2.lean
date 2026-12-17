module

public import Proofs.ZMod.ZmodLogNnreal3
public import Proofs.Metric.ZmodDistLogLe10
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem card_sum_le_of_log_lem (ST : AuxNs4477 w sc g S hi q J P s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (Y' : ∀ α, aux_sym_1797 → ZMod (ST.D α * ST.h ^ 2)) (hY' : ∀ α, AuxNs2909 (Y' α))
    (W : aux_sym_1797 → ∀ α, ZMod (ST.h * ST.D α)) (B : aux_sym_788) (hB : B.Is W) :
    -(∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2)) ≤
      aux_sym_6129 (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y') (B.aux_sym_191 w.A.toAuxStruct53) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.fld_2271.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hk : Setoid.ker W = B.aux_sym_353 := hB
  have htop : B.top w.A.toAuxStruct53 = aux_sym_9505 w.A.toAuxStruct53 W := by
    rw [aux_sym_788.top, aux_sym_9505, hk]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
  have h_step_44540 : (1 : ℝ) ≤ (P : ℝ) * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ (by linarith))
  have hfac : ∀ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * ((P : ℝ) * sc.T ^ 41) := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.fld_813 α
    exact (Real.log_le_log hpos hle).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α))
  have h_step_12852 : aux_sym_2804 (B.top w.A.toAuxStruct53) ^ 2 ≤ ST.aux_sym_5316.T ^ 2 := by
    rw [htop, aux_eq_lem_12804 hB.aux_decl_367, ST.fld_1516.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) := log_card_le_lem_38 hB.aux_decl_367
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.card_sum_le_of_nnreal_lem_4 ST.aux_sym_1681 hs' Y' hY' B h_step_12852
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * integralNnrealFinsetDef_3 ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) =
      ∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.fld_1516.2.1]
  have aux_sym_755 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2) := by
    rw [ST.fld_1516.2.2.2.2]; ring
  rw [hsum, aux_sym_755] at key
  linarith

end aux_sym_9833
