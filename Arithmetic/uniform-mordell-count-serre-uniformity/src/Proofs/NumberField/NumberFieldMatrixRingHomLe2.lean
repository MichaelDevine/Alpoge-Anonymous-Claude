module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix39
public import Proofs.NumberField.NumberFieldMatrixSubmoduleLe2

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace AuxNs6040

open AuxNs5042

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_451 (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_le_of_matrix_ring_hom_lem_2 (h_step_9734 : AuxNs2663) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : matrixZmodComplexDef_7 ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖aux_sym_4133 κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * aux_sym_4133 κ s τ y) = μ' ^ k * aux_sym_9481 ρ γ (aux_sym_4133 κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * matrixZmodPrimeDef_4 ρ S (aux_sym_4133 κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * matrixZmodPrimeDef_4 ρ S (aux_sym_4133 κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * aux_sym_4133 κ s τ y) := by
    simp only [matrixZmodPrimeDef_4, aux_sym_9481, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * aux_sym_4133 κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := norm_card_le_of_complex_lem_4 Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * aux_sym_4133 κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖aux_sym_9481 ρ γ (aux_sym_4133 κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  h_step_9734 p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (norm_le_of_matrix_zmod_lem_2 h_step_9734 hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, zmod_card_eq_lem_8, Nat.cast_pow] at hb
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_card_le_of_complex_lem_4 _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact aux_lem_451 S

end AuxNs6040

open AuxNs5042 AuxNs6040 in
theorem aux_lem_12531 : AuxNs6040 := by
  intro h_step_9608 hC h_step_33883 h_step_14757 h_step_266 h_step_9734 h_step_41931 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, aux_sym_3024, h_step_43008⟩ := hz
  obtain ⟨σ', hσ'⟩ := h_step_266 L ι σ
  have h_step_6784 := aux_le_lem_9682 hp
  have h_step_44895 : 20 ≤ p := le_trans (by norm_num) h_step_6784
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast h_step_6784
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have h_step_49645 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have aux_sym_6653 : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have h_step_29503 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply aux_sym_6653
    have h' := h_step_49645
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, h_step_43319, -, -⟩ := h_step_33883 _ _ h_step_29503
  obtain ⟨γ, hγ⟩ := zmod_exists_of_matrix_ring_hom_lem_2 h_step_9608 hC h_step_14757 h_step_44895 ht hs hw σ' aux_sym_3024 h_step_43319
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖aux_sym_4133 κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [aux_sym_4133, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((h_step_41931 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := norm_le_of_matrix_ring_hom_lem_2 h_step_9734 hw S σ' _ hθ hγ x
  have h_step_22632 : σ (z x) = σ' (μ ^ k * matrixZmodPrimeDef_4 ρ S (aux_sym_4133 κ s τ) x) := by rw [← hσ', h_step_43008]
  have h_step_15412 : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact eq_of_complex_lem_665 h_step_49645 h_step_43319
  have h_step_6372 : σ (algebraMap F L (aux_sym_4971 W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (aux_sym_4971 W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [aux_sym_4971, map_div₀, map_pow, hσ']
    have hμ' := h_step_43319.1
    rw [e1, h_step_43319.2.1, h_step_15412]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 h_step_43319.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, h_step_22632, h_step_15412, h_step_6372, norm_mul, norm_pow]
  exact aux_sym_5092 (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (norm_le_lem_173 hDL hfd) (le_max_left _ _)

end aux_sym_5167.AuxNs105.aux_sym_66
