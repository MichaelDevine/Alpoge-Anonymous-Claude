module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace AuxNs5042

variable {p : ℕ} [Fact p.Prime]

theorem norm_card_le_of_complex_lem_4 {α : Type} (t : Finset α) (f : α → ℂ) (M : ℝ)
    (h : ∀ a ∈ t, ‖f a‖ ≤ M) : ‖∑ a ∈ t, f a‖ ≤ t.card * M := by
  calc ‖∑ a ∈ t, f a‖ ≤ ∑ _a ∈ t, M := norm_sum_le_of_le t h
    _ = t.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem zmod_card_eq_lem_8 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

theorem card_le_of_matrix_zmod_lem_2 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((matrixZmodFinsetDef_7 J).card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : (matrixZmodFinsetDef_7 J).card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ]
      exact Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_le_of_matrix_zmod_lem_2 (h_step_9734 : AuxNs2663) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hw : matrixZmodComplexDef_7 ρ) (g : SL(2, ZMod p)) {φ : (Fin 3 → ZMod p) → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M)
    (x : Fin 3 → ZMod p) : ‖aux_sym_9481 ρ g φ x‖ ≤ (p : ℝ) ^ 3 * M := by
  have h := norm_card_le_of_complex_lem_4 Finset.univ (fun y => (∏ i, ρ g (x i) (y i)) * φ y) M
    (fun y _ => by
      rw [norm_mul, norm_prod]
      calc (∏ i, ‖ρ g (x i) (y i)‖) * ‖φ y‖ ≤ 1 * M :=
            mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using h_step_9734 p ρ hw (RingEquiv.refl ℂ) g (x i) (y i)) (hφ y) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul M)
  rwa [Finset.card_univ, zmod_card_eq_lem_8, Nat.cast_pow] at h

theorem zmod_exists_of_matrix_ring_hom_lem_2 (h_step_9608 : matrixZmodPrimeDef_13) (hC : submoduleRingHomComplexDef) (h_step_14757 : AuxNs6855) {n s k : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p)
    (ht : auxDef_9115 p n s k) (hs : complexExpSumDef_7 n κ) (hw : matrixZmodComplexDef_7 ρ) (σ : ℂ ≃+* ℂ) {c₄ c₆ μ μ' : ℂ}
    {τ τ' : ℍ} (aux_sym_3024 : auxDef_8123 c₄ c₆ τ μ) (h_step_43319 : auxDef_8123 (σ c₄) (σ c₆) τ' μ') :
    ∃ γ : SL(2, ℤ), ∀ y, σ (μ ^ k * aux_sym_4133 κ s τ y) =
      μ' ^ k * aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (aux_sym_4133 κ s τ') y := by
  have hF := fun x => h_step_14757 p n s k κ ρ hp ht hs hw x
  choose g hg hint _ _ using hF
  have h_step_4769 : ∀ x, (g x : ℍ → ℂ) = fun τ => aux_sym_4133 κ s τ x := fun x => funext (hg x)
  have h_step_25479 := (h_step_9608 p n s k κ ρ hp ht hs hw).1
  have h_step_14951 : ∀ (γ : SL(2, ℤ)) x, (g x : ℍ → ℂ) ∣[(k : ℤ)] γ =
      ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) • (g y : ℍ → ℂ) := by
    intro γ x
    funext τ
    rw [h_step_4769, h_step_25479 γ τ x]
    simp [aux_sym_9481, Finset.sum_apply, hg]
  obtain ⟨γ, hγ⟩ := hC p (Fin 3 → ZMod p) (fun _ => k) g σ (Equiv.refl _) (by omega) (fun _ => rfl)
    (fun x γ => by
      rw [h_step_14951 γ x]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl, rfl⟩))
    (fun x m => by obtain ⟨a, ha⟩ := hint x m; simp [ha])
    c₄ c₆ τ τ' μ μ' aux_sym_3024 h_step_43319
  refine ⟨γ, fun y => ?_⟩
  have h := hγ y
  simp only [Equiv.refl_apply] at h
  rw [← hg y, h, h_step_4769, h_step_25479 γ τ' y]

theorem norm_le_of_matrix_ring_hom_lem_3 (h_step_9734 : AuxNs2663) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : matrixZmodComplexDef_7 ρ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖aux_sym_4133 κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * aux_sym_4133 κ s τ y) = μ' ^ k * aux_sym_9481 ρ γ (aux_sym_4133 κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsum : μ ^ k * matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x =
      ∑ h ∈ matrixZmodFinsetDef_7 J, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * aux_sym_4133 κ s τ y) := by
    simp only [matrixZmodComplexDef_8, aux_sym_9481, Finset.sum_apply, Finset.mul_sum]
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
  rw [hsum, map_sum]
  calc _ ≤ ((matrixZmodFinsetDef_7 J).card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_card_le_of_complex_lem_4 _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact card_le_of_matrix_zmod_lem_2 J

theorem eq_of_complex_lem_665 {d c₄ c₆ μ : ℂ} {τ : ℍ} (hd : 1728 * d = c₄ ^ 3 - c₆ ^ 2)
    (h : auxDef_8123 c₄ c₆ τ μ) : d = μ ^ 12 * ModularForm.discriminant τ := by
  obtain ⟨-, h4, aux_sym_10106⟩ := h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  subst h4 aux_sym_10106
  linear_combination hd / 1728

theorem norm_le_lem_173 (hDL : normDef_37) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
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

theorem aux_sym_5092 {k s : ℕ} (aux_sym_1427 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10) {P Z m e D M : ℝ}
    (hP : 10 ^ 7 ≤ P) (h_step_1054 : 0 ≤ Z)
    (aux_sym_5944 : Z ≤ P ^ 4 * (P ^ 3 * (m ^ k * (P ^ 3 * (1000 * P ^ 2 * e ^ s))))) (hm : 0 < m) (he : 0 < e)
    (hD : D = e ^ 24) (hinv : 1 / D ≤ 1000 * M) (hM : 1 ≤ M) :
    Z ^ 24 / (m ^ 12 * D) ^ (2 * k) ≤ P ^ 300 * M ^ 3 := by
  subst hD
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  set A : ℝ := 1000 * P ^ 12 with hA
  have hZ' : Z ≤ A * (m ^ k * e ^ s) := by rw [hA]; convert aux_sym_5944 using 1; ring
  have h_step_28292 : Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := by
    calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k)
        ≤ (A * (m ^ k * e ^ s)) ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) := by
          gcongr
      _ = A ^ 24 * (1 / e ^ 24) ^ 3 := by
          have hm' : m ≠ 0 := hm.ne'
          have aux_sym_7719 : e ≠ 0 := he.ne'
          rcases aux_sym_1427 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have h_step_6343 : 0 ≤ 1 / e ^ 24 := by positivity
  have h_step_32201 : (1 / e ^ 24) ^ 3 ≤ (1000 * M) ^ 3 := pow_le_pow_left₀ h_step_6343 hinv 3
  have h_step_32520 : (10 : ℝ) ^ 84 ≤ P ^ 12 := by
    calc (10 : ℝ) ^ 84 = ((10 : ℝ) ^ 7) ^ 12 := by norm_num
      _ ≤ P ^ 12 := pow_le_pow_left₀ (by norm_num) hP 12
  have hconst : A ^ 24 * 1000 ^ 3 ≤ P ^ 300 := by
    rw [hA]
    have h_step_29820 : (0 : ℝ) ≤ P ^ 288 := by positivity
    calc (1000 * P ^ 12) ^ 24 * 1000 ^ 3 = 10 ^ 81 * P ^ 288 := by ring
      _ ≤ P ^ 12 * P ^ 288 := by nlinarith
      _ = P ^ 300 := by ring
  calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := h_step_28292
    _ ≤ A ^ 24 * (1000 * M) ^ 3 := by gcongr
    _ = A ^ 24 * 1000 ^ 3 * M ^ 3 := by ring
    _ ≤ P ^ 300 * M ^ 3 := by gcongr

def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

theorem aux_le_lem_838 (m : ℕ) (hm : 24 ≤ m) : 10 ^ 7 ≤ auxDef_396 m :=
  (by norm_num : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.pow_le_pow_right (by norm_num) hm)

theorem aux_le_lem_9682 {q : ℕ} (hq : auxDef_5059 ≤ q) : 10 ^ 7 ≤ q :=
  (aux_le_lem_838 (2 ^ 160) (by norm_num)).trans hq

end AuxNs5042

open AuxNs5042 in
theorem aux_lem_22619 : AuxNs5042 := by
  intro h_step_9608 hC h_step_33883 h_step_14757 h_step_266 h_step_9734 h_step_41931 hDL F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp ht hs hw hz σ x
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
  have hnum := norm_le_of_matrix_ring_hom_lem_3 h_step_9734 hw J σ' _ hθ hγ x
  have h_step_22632 : σ (z x) = σ' (μ ^ k * matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x) := by rw [← hσ', h_step_43008]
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
