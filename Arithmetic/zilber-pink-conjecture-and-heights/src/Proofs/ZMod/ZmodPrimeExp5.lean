module
public import Proofs.ZMod.ZmodPrimeNnreal41
public import Proofs.ZMod.ZmodPrimeExpLe2
public import Proofs.Measure.MeasurableMeasureIntegrableLe78
public import Proofs.Metric.ZmodPrimeDistLe23
import Proofs.Metric.ZmodPrimeDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem of_zmod_exp_lem (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (s : Option ℤ) (hs : zmodOptionDef_3 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_step_2835 : i ∉ A) (h_step_14430 : j ∉ A) (aux_sym_6518 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : aux_sym_297 (fun ω => zmodOptionDef_4 E i j s ω ≠ aux_sym_6518 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, aux_sym_297 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ aux_sym_1872) :
    let x := zmodNnrealDef_33 S n b E i j
    ∀ r, aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2 + 2 * N.card * primeNnrealFinsetDef_4 p n b i j A t -
        cardDef_67 aux_sym_1872 T τ (Fintype.card I) N.card ≤
      aux_sym_2804 (aux_sym_312 p (insert (zmodOptionDef_3 p s) N) (Function.update (auxDef_1360 x) (zmodOptionDef_3 p s) (t • aux_sym_9505 W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, h_step_23585, h_step_275, h1, h2⟩ :=
    zmod_card_le_of_exp_lem S b N hW hT hn hij hcard hb aux_sym_6184 hsupp hint h_step_45899 hk aux_sym_3898 hτ h_step_13612 E hE s hs Z aux_sym_5944 hΘ A
      h_step_2835 h_step_14430 aux_sym_6518 κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ aux_decl_165 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ aux_decl_165 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(aux_sym_3898 m μ h0).2.1, (aux_sym_3898 m μ h0).2.2⟩
  have hex := finset_card_le_of_zmod_lem_3 S i j b N hW hij hb hint' hd h_step_45899 hk E'' hU hs hF h_step_23585 A h_step_2835 h_step_14430 h_step_275 t r
  have hnum := finset_card_le_of_zmod_lem_10 hW hT hn (hb i) (hb j) (fun m μ => aux_sym_6184 i m μ) (hsupp i) hint N hk aux_sym_3898 t ht
  simp only [AuxNs5447.eq_of_zmod_finset_lem_4] at hex ⊢
  have hφ : 0 ≤ aux_sym_2300 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold aux_sym_2300
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * aux_sym_2300 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have aux_sym_2708 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
  have h4 : aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left aux_sym_2708 hB
  have h5 : aux_sym_1872 ^ 2 * T ^ 4 ≤ aux_sym_1872 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * aux_sym_2300 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have h_step_38681 : 2 * (10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * aux_sym_2300 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * aux_sym_1872 ^ 2 * T ^ 2 ≤
      cardDef_67 aux_sym_1872 T τ (Fintype.card I) N.card := by
    unfold cardDef_67
    nlinarith
  unfold primeNnrealFinsetDef_4
  linear_combination h1 + hex + h2 + 2 * hnum + h_step_38681

end aux_sym_9833.Field
