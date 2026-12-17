module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma of_prime_lem_127 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, auxDef_9115 p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, h_step_21241⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, h_step_21241, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, h_step_21241, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma aux_lem_544 {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma of_weierstrass_ring_hom_lem_2 {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (aux_sym_4971 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have h_step_49645 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have aux_sym_8036 : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← h_step_49645]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => aux_sym_8036 (by rw [h, sub_self]), ?_⟩
  rw [← h_step_49645, aux_sym_4971, map_div₀, map_pow]
  field_simp

private lemma aux_sym_5496 {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma aux_eq_lem_7338 : auxDef_5059 = auxDef_2559 160 := rfl

private lemma aux_le_lem_1529 (k : ℕ) (hk : 3 ≤ k) : 20 ≤ auxDef_2559 k := by
  unfold auxDef_2559
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma aux_le_lem_10213 {p : ℕ} (h : auxDef_5059 ≤ p) : 20 ≤ p := by
  rw [aux_eq_lem_7338] at h
  have := aux_le_lem_1529 160 (by norm_num)
  omega

private lemma log_le_lem_677 {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have h_step_17156 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma eq_of_matrix_zmod_lem_25 (h_step_9608 : matrixZmodPrimeDef_13) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h_step_41701 : 20 ≤ p)
    (h_step_7797 : auxDef_9115 p n s k) (hκ : complexExpSumDef_7 n κ) (hρ : matrixZmodComplexDef_7 ρ) (τ : ℍ) :
    aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ := by
  have hk : Even k := by
    rcases h_step_7797.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (h_step_9608 p n s k κ ρ h_step_41701 h_step_7797 hκ hρ).1 (-1) τ
  have aux_sym_5060 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have h_step_55422 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [aux_sym_5060, ModularForm.SL_slash_apply] at h
  have aux_sym_4595 : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [aux_sym_4595, hden] at h
  have aux_sym_5406 : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [aux_sym_5406, mul_one] at h
  have aux_sym_8385 : aux_sym_9481 ρ (-1) (aux_sym_4133 κ s τ) x =
      aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [aux_sym_9481, aux_sym_4133, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [aux_sym_8385, aux_sym_4133] at h
  exact (mul_right_cancel₀ h_step_55422 h).symm

theorem aux_lem_19597 : auxDef_3023 := by
  intro h_step_54171 h_step_32577 h_step_9608 h_step_47310 h_step_14264 h_step_5812 aux_sym_7634 h_step_54536 h_step_37224 h_step_41842 h_step_20409 h_step_51528 F _ _ W p T hΔ hp h_step_16030
    hd h_step_26621 hnot h_step_3546
  have : Fact p.Prime := ⟨hp⟩
  have h_step_41701 : 20 ≤ p := aux_le_lem_10213 h_step_16030
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, h_step_7797, hk⟩ := of_prime_lem_127 p hp h5
  have hn := h_step_7797.1
  obtain ⟨κ, hκ⟩ := h_step_54171 n hn
  obtain ⟨ρ, hρ⟩ := h_step_32577 p h5
  have h_step_44540 : weierstrassNumberFieldDef_8 W p T := ⟨h_step_26621, hnot, h_step_3546⟩
  obtain ⟨x, y, hxy⟩ := h_step_14264 F W p T hΔ hp h5 h_step_44540
  rcases h_step_5812 F W p n s k κ ρ T hΔ h_step_16030 h_step_7797 hκ hρ h_step_44540 with hθ | aux_sym_6647
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ auxDef_8123 (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (aux_sym_4971 W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = zmodComplexDef_5 τ a + zmodComplexDef_5 τ b ∧ φ y = zmodComplexDef_5 τ a * zmodComplexDef_5 τ b ∧
      matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := aux_lem_544 φ
    obtain ⟨aux_sym_8036, hj⟩ := of_weierstrass_ring_hom_lem_2 W φ hΔ
    obtain ⟨τ, μ, hfd, aux_sym_3024, -, aux_sym_5417⟩ := h_step_47310 (φ W.c₄) (φ W.c₆) aux_sym_8036
    have h_step_43319 : auxDef_8123 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact aux_sym_3024
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, h_step_47458, hra, aux_sym_9763, hs0⟩ := aux_sym_6647 ι τ μ h_step_43319
    refine ⟨τ, μ, J, a, b, c, hfd, aux_sym_3024, by rw [hj]; exact aux_sym_5417, hc, ha, hb, haJ, h_step_47458, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, aux_sym_9763]
    · rw [← hι, hxy.2, map_mul, hra, aux_sym_9763]
  apply h_step_51528 F W p T x y hΔ hp h_step_16030 h_step_44540 hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, aux_sym_3024, -, hc, ha, hb, haJ, h_step_47458, hsx, hsy, hs0⟩ := place φ
    exact aux_sym_7634 p n s k κ ρ J a b c F W φ τ μ x y w h_step_16030 h_step_7797 hκ hρ hΔ hc ha hb haJ h_step_47458 aux_sym_3024 hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact h_step_54536 F W p T x y w hΔ hp h_step_41701 hd h_step_44540 hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, aux_sym_3024, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨aux_sym_8036, hj⟩ := of_weierstrass_ring_hom_lem_2 W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases aux_sym_5496 hr with rfl | rfl
    · exact h_step_20409 p τ _ _ μ _ h5 hfd aux_sym_3024 aux_sym_8036 ha
    · exact h_step_20409 p τ _ _ μ _ h5 hfd aux_sym_3024 aux_sym_8036 hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, aux_sym_3024, aux_sym_5417, hc, ha, hb, haJ, h_step_47458, hsx, hsy, hs0⟩ := place φ
    obtain ⟨aux_sym_8036, hj⟩ := of_weierstrass_ring_hom_lem_2 W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨zmodComplexDef_5 τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : zmodComplexDef_5 τ a = zmodComplexDef_5 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [zmodComplexDef_5, ha0]
        rw [hl, hj]
        exact h_step_41842 p τ _ _ μ h5 hfd aux_sym_3024 aux_sym_8036
      by_cases aux_sym_989 : b 0 = 0
      · refine ⟨zmodComplexDef_5 τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : zmodComplexDef_5 τ b = zmodComplexDef_5 τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [zmodComplexDef_5, aux_sym_989]
        rw [hl, hj]
        exact h_step_41842 p τ _ _ μ h5 hfd aux_sym_3024 aux_sym_8036
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (h_step_37224 p n κ ρ J a b c τ h_step_16030 hn hκ hρ hneg
        (eq_of_matrix_zmod_lem_25 h_step_9608 p n s k κ ρ h_step_41701 h_step_7797 hκ hρ τ) hc ha hb haJ h_step_47458 ha0 aux_sym_989 hfd hy)
    · left
      push Not at hy
      have := log_le_lem_677 h_step_41701
      linarith

end AuxNs3019
