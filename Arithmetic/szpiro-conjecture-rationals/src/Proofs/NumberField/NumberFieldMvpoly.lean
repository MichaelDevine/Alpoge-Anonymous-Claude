module
public import Proofs.WittVector.WittNumberFieldMvpoly4
public import Proofs.WittVector.WittNumberFieldMvpoly27
public import Proofs.NumberField.NumberFieldMvpolyPoly13

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

theorem aux_lem_20727 (h1 : numberFieldPolyFinrankDef_28) (h2 : numberFieldMvpolyPolyDef_16) (h3 : numberFieldMvpolyPolyDef) (h4 : wittNumberFieldPolyDef) (h5 : numberFieldMvpolyPolyDef_15) (aux_sym_10106 : wittNumberFieldMvpolyDef_6) :
    cardDef_132 aux_sym_10515 := by
  classical
  refine ⟨aux_le_lem_1841, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd aux_sym_1930 hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ h_step_23533 hz hρ hu hM h_step_47385
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, h_step_3918, h_step_16341, hNe⟩ := h2 F d θ f Δ co hT
  have h_step_18664 : (0 : ℝ) < (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (aux_lt_lem_759 k))
  obtain ⟨ρ', h_step_25798, h_step_43467, h_step_10896⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' h_step_18664).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_step_3224, hpk, h_step_17180⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd aux_sym_1930 hn hs
    h_step_3918 h_step_16341 hNe h_step_25798 h_step_43467 h_step_10896 hC hJ₀ h_step_23533 hz hρ hu hM h_step_47385
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => h_step_3224 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => h_step_3224 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (aux_le_lem_1841 k)) hpk, hσ, ?_⟩
  exact aux_sym_10106 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd aux_sym_1930 hNe (fun i => (hρ i).1) h_step_10896 hΔ hσ h_step_17180

theorem aux_lem_13763 (t0 : auxDef_10301) (t1 : numberFieldPolyFinrankDef_40) (t2 : numberFieldPolyFinrankDef_49) (aux_sym_9222 : numberFieldPolyFinrankDef_3) (aux_sym_8421 : numberFieldPolyFinrankDef_4)
    (n1 : numberFieldMvpolyPolyDef_16) (r1 : numberFieldMvpolyPolyDef) (e0 : auxDef_12440) (e1 : wittPolyPrimeDef_11) (a1 : numberFieldMvpolyPolyDef_15)
    (x0 : auxDef_4378) (x1 : wittPrimeDef_3) (aux_sym_9368 : wittAlgHomPrimeDef_3) (aux_sym_9616 : wittPrimeCoeffDef_25) (aux_sym_647 : submoduleAlgHomPrimeDef) (aux_sym_3929 : primeDef_9) (aux_sym_3541 : wittRingHomAlgHomDef_2)
    (aux_sym_3114 : wittNumberFieldMvpolyDef_5) (aux_sym_8301 : wittNumberFieldMvpolyDef_22) : cardDef_132 aux_sym_10515 :=
  aux_lem_20727 (t0 t1 t2 aux_sym_9222 aux_sym_8421) n1 r1 (e0 e1) a1 (x0 x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541 aux_sym_3114 aux_sym_8301)

end aux_sym_5167
