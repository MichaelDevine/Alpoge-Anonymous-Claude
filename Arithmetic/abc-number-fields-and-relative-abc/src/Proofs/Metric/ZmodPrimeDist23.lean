import Proofs.Metric.ZmodPrimeDist20
import Proofs.Measure.MeasurableMeasureZmodLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.ZmodPrimeNs3
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs1028.AuxNs2799 aux_sym_4249.AuxNs1028.AuxNs594
  aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem aux_lem_15142 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {α γ : σ} (aux_sym_8036 : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    AuxNs2909 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (aux_lem_30302 (auxDef_6973 α γ b c) (aux_surjective_lem_35 aux_sym_8036 hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [auxDef_6973]
  · simp [auxDef_6973, hδ]

theorem aux_sym_3367 : AuxNs5300 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn aux_sym_8036 hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zmod_eq_lem_161 hn] using hN) isUnit
    (by rw [zmod_eq_lem_161 hn, zmod_eq_lem_161 hn, div_mul_cancel₀ _ hp])
  simp only [zmod_eq_lem_161 hn] at bound
  have hinj : Function.Injective fun v => algHomZmodDef_7 (((N v : ℤ) : ZMod p)) := aux_injective_lem_13.comp hN
  have h_step_14318 : ∀ v, AuxNs2909 fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using aux_lem_15142 hE aux_sym_8036 isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := aux_lem_15142 hE aux_sym_8036 isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have h_step_41611 := eq_of_zmod_nnreal_lem_26 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := algHomZmodDef_7 (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := aux_decl_254 (K := AlgebraicClosure (ZMod p)) p (fun v => algHomZmodDef_7 (((N v : ℤ) : ZMod p))) z s with hh
  have aux_sym_10973 := dist_sum_le_lem_23 W.mass p hinj u z s
  have aux_sym_10473 := dist_sum_le_lem_23 W.mass p hinj z z s
  have h_step_13461 : aux_sym_10020.aux_sym_2804 h ≤ k * aux_sym_10020.aux_sym_2804 (ζ E a) := aux_sym_10473.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => eq_of_zmod_nnreal_lem_26 hζ (h_step_14318 v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have aux_sym_3679 : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (aux_decl_254 (K := AlgebraicClosure (ZMod p)) p
        (fun v => algHomZmodDef_7 (((N v : ℤ) : ZMod p))) u s) h
    linarith [aux_sym_10973.1]
  have aux_sym_6129 : k * aux_sym_10020.aux_sym_2804 (ζ E a) ^ 2 -
      (aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) + e) ≤
      aux_sym_10020.aux_sym_6129 h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have aux_sym_6833 := dist_nnreal_le_lem_3 hk h_step_13461 h_step_41611 aux_sym_6129 aux_sym_3679
  refine ⟨aux_sym_6833.1, aux_sym_6833.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : aux_sym_10020.aux_sym_2804 h = dist h 0 := rfl
  linarith

end aux_sym_5167.E.AuxNs430.aux_sym_8188.ZmodPrimeNs3
