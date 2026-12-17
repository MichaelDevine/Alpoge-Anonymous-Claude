module
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrix35
public import Proofs.Galois.GaloisNumberFieldDistLe46
public import Proofs.Galois.GaloisNumberFieldFinrankLe13
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs41
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs4686

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

theorem aux_eq_lem_1182 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {m : ℕ} (D₁ D₂ : aux_sym_10033.AuxStruct29 M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem le_of_finset_lem (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D)
    (h3 : 3 * τ ≤ h_step_25573)
    {t : ℝ} (aux_sym_799 : 1 ≤ t) (ht : t ≤ aux_sym_1872) {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : aux_sym_297 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ h_step_25573 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_step_14430 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, auxDef_10189 (V (some γ)) Z) :
    ∃ y : w.W.M.F, AuxNs2652 y (auxDef_4286 aux_sym_1872 T) ∧ dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
      aux_sym_2804 y ^ 2 ≤ aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ h_step_6667 : aux_sym_10033.AuxStruct29 w.W.M (k + 1), (∀ v : Fin k, h_step_6667.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_6667.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_6667.R v.castSucc = D.R v) →
        h_step_6667.g (Fin.last k) = aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint L) → h_step_6667.z (Fin.last k) = y →
        h_step_6667.R (Fin.last k) = auxDef_4286 aux_sym_1872 T →
        2 * k * integralAlgHomNnrealDef n b j aux_sym_5829 A₀ t -
            aux_sym_6032 aux_sym_1872 T h_step_25573 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have aux_sym_6142 : 0 < k := by have := hI.hk; omega
  have h_step_53081 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have aux_sym_3785 : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have h_step_25182 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists ω (hI.aux_sym_9320 ⟨0, aux_sym_6142⟩) aux_sym_3785
    obtain ⟨E, hE⟩ := hI.aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, h_step_33559, hny⟩ := dist_le_of_exp_card_lem w hI.hT hI.aux_sym_4053 hI.aux_sym_10160 aux_sym_799 ht Z aux_sym_5944 hΘ
  have h_step_22805 : 0 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold cardDef_67 aux_sym_2300; positivity
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith [hI.aux_sym_4053]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold aux_sym_6032
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * aux_sym_1872 * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro h_step_6667 h_step_234 h_step_11302 h_step_30612 hgl h_step_8231 h_step_24145
  have aux_sym_1093 := hI.aux_sym_1093
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (aux_sym_1872 * T)]
  have hB0 : 0 ≤ B := (aux_sym_9833.Field.Ext.aux_sym_5700 _ (hI.hfin ⟨0, aux_sym_6142⟩)).trans (hI.hD ⟨0, aux_sym_6142⟩)
  have h_step_36264 : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (auxDef_4286 aux_sym_1872 T : ℝ) ≤ R := by
    unfold auxDef_4286
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity)
    linarith
  have h_step_19772 : w.aux_decl_136 y ≤ R := by linarith
  obtain ⟨E₁, h_step_45448, h_step_47022, h_step_54455, h_step_30789, h_step_48425, h_step_43445, h_step_36500⟩ :=
    card_le_of_log_lem w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.aux_sym_5417 hI.aux_sym_10160 h_step_36264 hI.hΛ y hyf hyI hR₁ h_step_19772
  obtain ⟨-, aux_sym_6778⟩ := finset_ne_zero_lem_10 w ω hI.hω E₁
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun _ => ε) _ fun v _ => hI.aux_sym_9320 v
  have hc := AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω hI.aux_sym_10702 aux_sym_3246) aux_sym_6778
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, h_step_32314, ⟨h_step_27582, h_step_32744⟩, h_step_3973⟩ := AuxNs26.AuxNs6603.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.aux_sym_10702
      unfold AuxNs26.AuxNs6603 at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have h_step_7867 : P ∈ w.aux_sym_5458 := hI.hω h_step_32314
  obtain ⟨h_step_41180, h_step_29080⟩ := hI.aux_sym_1020 P h_step_32314
  have key := alg_hom_card_le_of_zmod_lem_4 hI h3 h_step_32314 h_step_41180 h_step_29080 h_step_27582 (fun v => h_step_32744 v (Finset.mem_univ v) h_step_41180 h_step_29080) aux_sym_799 ht Z
    aux_sym_5944 hΘ κ hκ A₀ h_step_14430 hA E₁ h_step_45448 h_step_47022 h_step_54455 (by rw [h_step_48425]; exact h_step_33559 P h_step_7867)
    (fun hP nd hnd aux_sym_10077 z hz s p hp => h_step_3973 hP nd hnd aux_sym_10077 z hz s p hp)
  have h_step_12015 : E₁.toAuxStruct29 = h_step_6667 := by
    apply aux_eq_lem_1182
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, h_step_47022, hgl, matrix_eq_lem_97]
      | cast v => rw [E₁.cast, h_step_45448, h_step_234, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_step_48425, h_step_8231]
      | cast v => rw [h_step_54455, h_step_11302]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [h_step_43445, h_step_24145]
      | cast v => rw [h_step_30789, h_step_30612]
  have hh : E₁.h w.W.mass = h_step_6667.aux_sym_228 := by rw [← h_step_12015]
  rw [hh] at key
  exact key

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs41
