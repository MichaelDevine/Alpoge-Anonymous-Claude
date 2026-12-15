module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace MatrixLinearNs2052

variable {p : ℕ} [Fact p.Prime]

theorem card_norm_sum_le_lem {α : Type} (t : Finset α) (f : α → ℂ) (M : ℝ)
    (h : ∀ a ∈ t, ‖f a‖ ≤ M) : ‖∑ a ∈ t, f a‖ ≤ t.card * M := by
  calc ‖∑ a ∈ t, f a‖ ≤ ∑ _a ∈ t, M := norm_sum_le_of_le t h
    _ = t.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem matrix_card_zmod_le_lem_4 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

theorem card_le_of_matrix_zmod_lem_2 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((matrixZmodMatrixDef_20 J).card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : (matrixZmodMatrixDef_20 J).card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ]
      exact Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_le_of_matrix_lem_30 (h_step_hyp_11080 : CoreArithmeticNs1542) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hw : IsMatrixZmodMatrixExistsPred2 ρ) (g : SL(2, ZMod p)) {φ : (Fin 3 → ZMod p) → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M)
    (x : Fin 3 → ZMod p) : ‖matrixZmodDef_28 ρ g φ x‖ ≤ (p : ℝ) ^ 3 * M := by
  have h := card_norm_sum_le_lem Finset.univ (fun y => (∏ i, ρ g (x i) (y i)) * φ y) M
    (fun y _ => by
      rw [norm_mul, norm_prod]
      calc (∏ i, ‖ρ g (x i) (y i)‖) * ‖φ y‖ ≤ 1 * M :=
            mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using h_step_hyp_11080 p ρ hw (RingEquiv.refl ℂ) g (x i) (y i)) (hφ y) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul M)
  rwa [Finset.card_univ, matrix_card_zmod_le_lem_4, Nat.cast_pow] at h

theorem zmod_eq_of_matrix_lem_36 (h_step_hyp_10942 : IsMatrixPrimeZmodExistsPred6) (hC : IsSubmoduleCoeffAbsExistsPred) (h_step_hyp_16752 : CoreArithmeticNs3986) {n s k : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p)
    (ht : IsPrimeZmodDvdPred p n s k) (hs : IsCoprimeSumExistsPred2 n κ) (hw : IsMatrixZmodMatrixExistsPred2 ρ) (σ : ℂ ≃+* ℂ) {c₄ c₆ μ μ' : ℂ}
    {τ τ' : ℍ} (absDef_164 : IsAbelianHeightsNeZeroPred52 c₄ c₆ τ μ) (h_step_hyp_48954 : IsAbelianHeightsNeZeroPred52 (σ c₄) (σ c₆) τ' μ') :
    ∃ γ : SL(2, ℤ), ∀ y, σ (μ ^ k * contDef_28 κ s τ y) =
      μ' ^ k * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (contDef_28 κ s τ') y := by
  have hF := fun x => h_step_hyp_16752 p n s k κ ρ hp ht hs hw x
  choose g hg hint _ _ using hF
  have h_step_hyp_5430 : ∀ x, (g x : ℍ → ℂ) = fun τ => contDef_28 κ s τ x := fun x => funext (hg x)
  have h_step_hyp_28838 := (h_step_hyp_10942 p n s k κ ρ hp ht hs hw).1
  have h_step_hyp_16958 : ∀ (γ : SL(2, ℤ)) x, (g x : ℍ → ℂ) ∣[(k : ℤ)] γ =
      ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) • (g y : ℍ → ℂ) := by
    intro γ x
    funext τ
    rw [h_step_hyp_5430, h_step_hyp_28838 γ τ x]
    simp [matrixZmodDef_28, Finset.sum_apply, hg]
  obtain ⟨γ, hγ⟩ := hC p (Fin 3 → ZMod p) (fun _ => k) g σ (Equiv.refl _) (by omega) (fun _ => rfl)
    (fun x γ => by
      rw [h_step_hyp_16958 γ x]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl, rfl⟩))
    (fun x m => by obtain ⟨a, ha⟩ := hint x m; simp [ha])
    c₄ c₆ τ τ' μ μ' absDef_164 h_step_hyp_48954
  refine ⟨γ, fun y => ?_⟩
  have h := hγ y
  simp only [Equiv.refl_apply] at h
  rw [← hg y, h, h_step_hyp_5430, h_step_hyp_28838 γ τ' y]

theorem norm_le_of_matrix_lem_34 (h_step_hyp_11080 : CoreArithmeticNs1542) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : IsMatrixZmodMatrixExistsPred2 ρ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖contDef_28 κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * contDef_28 κ s τ y) = μ' ^ k * matrixZmodDef_28 ρ γ (contDef_28 κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsum : μ ^ k * zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x =
      ∑ h ∈ matrixZmodMatrixDef_20 J, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * contDef_28 κ s τ y) := by
    simp only [zmodMatrixZmodDef_8, matrixZmodDef_28, Finset.sum_apply, Finset.mul_sum]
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
  rw [hsum, map_sum]
  calc _ ≤ ((matrixZmodMatrixDef_20 J).card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        card_norm_sum_le_lem _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact card_le_of_matrix_zmod_lem_2 J

theorem discr_eq_lem_56 {d c₄ c₆ μ : ℂ} {τ : ℍ} (hd : 1728 * d = c₄ ^ 3 - c₆ ^ 2)
    (h : IsAbelianHeightsNeZeroPred52 c₄ c₆ τ μ) : d = μ ^ 12 * ModularForm.discriminant τ := by
  obtain ⟨-, h4, core_arithmetic_eq_lem_23628⟩ := h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  subst h4 core_arithmetic_eq_lem_23628
  linear_combination hd / 1728

theorem discr_norm_le_lem_2 (hDL : IsDiscrNormLePred) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    1 / ‖ModularForm.discriminant τ‖ ≤
      1000 * max 1 ‖ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ‖ := by
  have hΔ : ModularForm.discriminant τ ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  have hpos : 0 < ‖ModularForm.discriminant τ‖ := norm_pos_iff.2 hΔ
  rw [norm_div, norm_pow]
  rcases le_max_iff.1 (hDL τ hτ) with h | h
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤ 1000 := by rw [div_le_iff₀ hpos]; linarith
      _ ≤ _ := by nlinarith [le_max_left 1 (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖)]
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤
          1000 * (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem matrix_linear_le_lem_1096 {k s : ℕ} (matrix_linear_exists_of_surj_lem : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10) {P Z m e D M : ℝ}
    (hP : 10 ^ 7 ≤ P) (h_diff_hyp : 0 ≤ Z)
    (IsConvexMeasureExistsPred82 : Z ≤ P ^ 4 * (P ^ 3 * (m ^ k * (P ^ 3 * (1000 * P ^ 2 * e ^ s))))) (hm : 0 < m) (he : 0 < e)
    (hD : D = e ^ 24) (hinv : 1 / D ≤ 1000 * M) (hM : 1 ≤ M) :
    Z ^ 24 / (m ^ 12 * D) ^ (2 * k) ≤ P ^ 300 * M ^ 3 := by
  subst hD
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  set A : ℝ := 1000 * P ^ 12 with hA
  have hZ' : Z ≤ A * (m ^ k * e ^ s) := by rw [hA]; convert IsConvexMeasureExistsPred82 using 1; ring
  have h_eq_hyp_4880 : Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := by
    calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k)
        ≤ (A * (m ^ k * e ^ s)) ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) := by
          gcongr
      _ = A ^ 24 * (1 / e ^ 24) ^ 3 := by
          have hm' : m ≠ 0 := hm.ne'
          have matrix_linear_eq_zero_lem_1192 : e ≠ 0 := he.ne'
          rcases matrix_linear_exists_of_surj_lem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have h_eq_hyp_1090 : 0 ≤ 1 / e ^ 24 := by positivity
  have h_step_hyp_36490 : (1 / e ^ 24) ^ 3 ≤ (1000 * M) ^ 3 := pow_le_pow_left₀ h_eq_hyp_1090 hinv 3
  have h_le_hyp_9116 : (10 : ℝ) ^ 84 ≤ P ^ 12 := by
    calc (10 : ℝ) ^ 84 = ((10 : ℝ) ^ 7) ^ 12 := by norm_num
      _ ≤ P ^ 12 := pow_le_pow_left₀ (by norm_num) hP 12
  have hconst : A ^ 24 * 1000 ^ 3 ≤ P ^ 300 := by
    rw [hA]
    have h_le_hyp_8324 : (0 : ℝ) ≤ P ^ 288 := by positivity
    calc (1000 * P ^ 12) ^ 24 * 1000 ^ 3 = 10 ^ 81 * P ^ 288 := by ring
      _ ≤ P ^ 12 * P ^ 288 := by nlinarith
      _ = P ^ 300 := by ring
  calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := h_eq_hyp_4880
    _ ≤ A ^ 24 * (1000 * M) ^ 3 := by gcongr
    _ = A ^ 24 * 1000 ^ 3 * M ^ 3 := by ring
    _ ≤ P ^ 300 * M ^ 3 := by gcongr

def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

theorem matrix_linear_le_lem_198 (m : ℕ) (hm : 24 ≤ m) : 10 ^ 7 ≤ IsAbelianHeightsLePred4 m :=
  (by norm_num : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.pow_le_pow_right (by norm_num) hm)

theorem combinatorics_graph_le_lem_2852 {q : ℕ} (hq : abelianHeightsDef_344 ≤ q) : 10 ^ 7 ≤ q :=
  (matrix_linear_le_lem_198 (2 ^ 160) (by norm_num)).trans hq

end MatrixLinearNs2052

open MatrixLinearNs2052 in
theorem matrix_linear_eq_lem_9558 : MatrixLinearNs2052 := by
  intro h_step_hyp_10942 hC h_le_hyp_9524 h_step_hyp_16752 h_step_hyp_336 h_step_hyp_11080 h_step_hyp_47432 hDL F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp ht hs hw hz σ x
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
  have hnum := norm_le_of_matrix_lem_34 h_step_hyp_11080 hw J σ' _ hθ hγ x
  have h_step_hyp_25610 : σ (z x) = σ' (μ ^ k * zmodMatrixZmodDef_8 ρ J (contDef_28 κ s τ) x) := by rw [← hσ', h_step_hyp_48598]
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
