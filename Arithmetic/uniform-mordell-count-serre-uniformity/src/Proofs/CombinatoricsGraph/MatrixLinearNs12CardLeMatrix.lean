module
public import Proofs.AbelianHeights.MatrixLinearNs12ZmodMatrixPrime
public import Proofs.MatrixLinear.MatrixLinearNs12CardNormSum

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace CombinatoricsGraphNs940

open MatrixLinearNs2052

variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_matrix_lem_2 (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_le_of_matrix_lem_28 (h_step_hyp_11080 : CoreArithmeticNs1542) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : IsMatrixZmodMatrixExistsPred2 ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖contDef_28 κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * contDef_28 κ s τ y) = μ' ^ k * matrixZmodDef_28 ρ γ (contDef_28 κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * zmodMatrixPrimeDef ρ S (contDef_28 κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * zmodMatrixPrimeDef ρ S (contDef_28 κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * contDef_28 κ s τ y) := by
    simp only [zmodMatrixPrimeDef, matrixZmodDef_28, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * contDef_28 κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := card_norm_sum_le_lem Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * contDef_28 κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖matrixZmodDef_28 ρ γ (contDef_28 κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  h_step_hyp_11080 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_30 h_step_hyp_11080 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, matrix_card_zmod_le_lem_4, Nat.cast_pow] at hb
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        card_norm_sum_le_lem _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact card_le_of_matrix_lem_2 S

end CombinatoricsGraphNs940

open MatrixLinearNs2052 CombinatoricsGraphNs940 in
theorem combinatorics_graph_eq_lem_2282 : CombinatoricsGraphNs940 := by
  intro h_step_hyp_10942 hC h_le_hyp_9524 h_step_hyp_16752 h_step_hyp_336 h_step_hyp_11080 h_step_hyp_47432 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, absDef_164, h_step_hyp_48598⟩ := hz
  obtain ⟨σ', hσ'⟩ := h_step_hyp_336 L ι σ
  have h_le_hyp_1826 := combinatorics_graph_le_lem_2852 hp
  have h_le_hyp_12504 : 20 ≤ p := le_trans (by norm_num) h_le_hyp_1826
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast h_le_hyp_1826
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have h_sum_hyp_324 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have core_arithmetic_exists_lem_828 : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have h_step_hyp_33510 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply core_arithmetic_exists_lem_828
    have h' := h_sum_hyp_324
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, h_step_hyp_48954, -, -⟩ := h_le_hyp_9524 _ _ h_step_hyp_33510
  obtain ⟨γ, hγ⟩ := zmod_eq_of_matrix_lem_36 h_step_hyp_10942 hC h_step_hyp_16752 h_le_hyp_12504 ht hs hw σ' absDef_164 h_step_hyp_48954
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖contDef_28 κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [contDef_28, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((h_step_hyp_47432 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := norm_le_of_matrix_lem_28 h_step_hyp_11080 hw S σ' _ hθ hγ x
  have h_step_hyp_25610 : σ (z x) = σ' (μ ^ k * zmodMatrixPrimeDef ρ S (contDef_28 κ s τ) x) := by rw [← hσ', h_step_hyp_48598]
  have h_step_hyp_17474 : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact discr_eq_lem_56 h_sum_hyp_324 h_step_hyp_48954
  have h_step_hyp_7262 : σ (algebraMap F L (jInv W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (jInv W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [jInv, map_div₀, map_pow, hσ']
    have hμ' := h_step_hyp_48954.1
    rw [e1, h_step_hyp_48954.2.1, h_step_hyp_17474]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 h_step_hyp_48954.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h_step_hyp_25610, h_step_hyp_17474, h_step_hyp_7262, norm_mul, norm_pow]
  exact matrix_linear_le_lem_1096 (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (discr_norm_le_lem_2 hDL hfd) (le_max_left _ _)

end Arithmetic2.Variants.MatrixLinearNs12
