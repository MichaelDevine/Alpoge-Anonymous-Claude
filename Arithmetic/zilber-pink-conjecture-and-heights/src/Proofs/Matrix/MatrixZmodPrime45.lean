module

public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Metric.ZmodPrimeDistLe23
public import Proofs.Measure.MeasurableMeasureIntegrable172
public import Proofs.ZMod.ZmodPrimeExp4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem of_zmod_lem_63 {n : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) : Cone.AuxNs6901 E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [aux_sym_378, Fin.sum_univ_two]
  · funext ω; simp [aux_sym_378, Fin.sum_univ_two]
  · simp [aux_sym_4010]

open Classical in
theorem of_zmod_exp_lem_2 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [Fintype h_step_39495] (X : aux_sym_1797 → ZMod M) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495)
    (h_step_1663 : AuxNs2909 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T) (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (hV : V none = aux_sym_1850 X)
    (h_step_47763 : ∀ a, Loc (V (some (.inl a))) ∧ auxDef_10189 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ auxDef_10189 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs1163 τ E V) :
    let x := zmodNnrealDef_33 S n b E none (some (.inr j))
    ∀ r, aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2 + 2 * N.card * (hi * primeNnrealSumDef p n (fun b' : σ₁ => b (some (.inr b'))) +
        nnrealFinsetSumDef_4 p n (b none) (b (some (.inr j)))) - cardDef_67 aux_sym_1872 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      aux_sym_2804 (aux_sym_312 p (insert OnePoint.infty N) (Function.update (auxDef_1360 x) OnePoint.infty (hi.toNNReal • aux_sym_9505 W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, h_step_42058, aux_sym_5944, hA, h1, h2⟩ := AuxNs5447.zmod_card_le_of_exp_lem_2 S j b N hW hT hn hcard hb aux_sym_6184 hsupp h_step_45899 hk hlo hlh hhi hτ h_step_13612
    X T₀ T₁ h_step_1663 hM h_step_44881 h_step_49748 V hV h_step_47763 hV₁ E hE
  have hnum := AuxNs5447.finset_card_le_of_log_lem_2 (T := T) (aux_sym_1872 := aux_sym_1872) (lo := lo) (hi := hi) j b N hW hT hn hb aux_sym_6184 hsupp hint hk aux_sym_3898
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ aux_decl_165 p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ aux_decl_165 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (aux_sym_3898 m μ h0).2
  have hex := finset_card_le_of_zmod_lem_3 S none (some (.inr j)) b N hW (by simp) hb hint' hd h_step_45899 hk E' h_step_42058 h_step_45899
    (of_zmod_lem_63 (E' none) (E' (some (.inr j)))) aux_sym_5944
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', h_step_48525, h2', h_step_54981⟩ := hA b' hb'
      exact ⟨Δ', Z', h_step_48525, h_step_54981, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.aux_sym_127 p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.aux_sym_127 p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [AuxNs5447.eq_of_zmod_finset_lem_4] at hex ⊢
  rw [AuxNs5447.eq_of_zmod_finset_lem_4] at hex ⊢
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith
  have hφ : 0 ≤ aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have aux_sym_10464 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have aux_sym_4104 : 0 ≤ aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have h_step_34827 : aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * aux_sym_2300 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 := by gcongr
      _ = aux_sym_1872 ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [cardDef_67]
  linarith

end aux_sym_9833
