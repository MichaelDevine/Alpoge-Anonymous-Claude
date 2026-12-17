module

public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open AuxNs3019.WeierstrassNumberFieldNs8


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma alg_hom_eq_lem_338 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have h_step_18726 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (alg_hom_le_lem_31 hvw hz.le).1
  have h2 := (alg_hom_le_lem_31 hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have aux_sym_8036 : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using h_step_18726
  exact aux_eq_lem_4055 h1 h2 (mul_inv_cancel₀ aux_sym_8036)

private lemma aux_le_lem_2727 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ aux_sym_7900 v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have aux_sym_8036 : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : aux_sym_7900 v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log aux_sym_8036, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma aux_lem_25283 {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ aux_sym_7900 v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma aux_exists_lem_208 (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases aux_sym_5980 : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := aux_sym_5980
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, aux_sym_4153⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact aux_sym_4153 ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using aux_sym_5980⟩

end Main

theorem aux_lem_31918 : auxDef_2258 := by
  intro hInt hInj h_step_32598 F L _ _ _ _ _ _ W p e S v w hΔ hp aux_sym_8215 he hS hvw h_step_26602 hj aux_sym_2075
  have h_step_39509 : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have h_step_40914 : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have h_step_36555 : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have h_step_6756 : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have h_step_18231 : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have h_step_15136 : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have h_step_24329 : (W.baseChange L).Δ ≠ 0 := by rw [h_step_39509]; exact (map_ne_zero _).mpr hΔ
  have h_step_14477 : w.valuation L (6 * p : L) = 1 := by
    have := alg_hom_eq_lem_338 hvw h_step_26602
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_step_24329
  have h_step_9721 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := aux_le_lem_2727 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := aux_eq_lem_5741 w h_step_14477
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z aux_sym_10234 h_step_14590 a ha
      have hlt := (alg_hom_le_lem_31 hvw aux_sym_10234).2 (lt_of_le_of_ne aux_sym_10234 h_step_14590)
      rw [ha, map_mul, map_mul, ← h_step_39509, mul_comm]
      simpa using aux_lt_lem_803 hD0 hlt
    rcases he with rfl | rfl
    · left
      have aux_sym_10234 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ h_step_9721 ?_
        have := aux_le_lem_8739 v 1728
        exact_mod_cast this
      have h_step_14590 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply aux_sym_2075
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have h_step_39194 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_step_39194] at h1
          exact h1
        exact_mod_cast aux_lem_25283 this
      have aux_sym_10106 := hstrict _ aux_sym_10234 h_step_14590 (W.c₆ ^ 2) (by field_simp)
      have h_step_25839 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [h_step_36555, ← map_pow]; exact aux_sym_10106
      refine ⟨h_step_25839, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_step_25839),
        map_mul, h1728,
        one_mul]
    · right
      have h_step_14590 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply aux_sym_2075
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have h_step_39194 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_step_39194] at h1
          exact h1
        exact_mod_cast aux_lem_25283 this
      have h4 := hstrict _ h_step_9721 h_step_14590 (W.c₄ ^ 3) (by field_simp)
      have h_step_6129 : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [h_step_40914, ← map_pow]; exact h4
      refine ⟨h_step_6129, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h_step_6129),
        map_mul, h1728, one_mul]
  have h_step_28713 : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have h_step_26621 : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨eq_of_weierstrass_prime_lem w hInt hInj _ h_step_24329 hp aux_sym_8215 h_step_14477 hcases h hR,
      eq_of_weierstrass_prime_lem_16 w hInt hInj _ h_step_24329 hp aux_sym_8215 h_step_14477 h_step_28713 h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨aux_sym_4665, aux_sym_6838, h_step_44093, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with h_step_7547
  have h_step_31466 : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨h_step_40211, h_step_38062⟩ := h_step_26621 aux_sym_4665 aux_sym_6838 h_step_44093 hpS
  obtain ⟨-, h_step_43164⟩ := h_step_31466 _ 6 (by norm_num) h_step_40211
  obtain ⟨-, h_step_5984⟩ := h_step_31466 _ 4 (by norm_num) h_step_38062
  push_cast at h_step_43164 h_step_5984
  set c : ℤ := -(WithZero.log (w.valuation L (12 * aux_sym_4665 + (W.baseChange L).b₂)) / 2) with h_step_47321
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : aux_sym_7900 v W.Δ ≠ 0 := fun h0 => aux_sym_2075 (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (alg_hom_le_lem_31 hvw hlt.le).2 hlt
      rw [← h_step_39509] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (alg_hom_le_lem_31 hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← h_step_39509] at this
      rw [← h_step_7547, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have h_step_47700 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have h_step_26045 : aux_sym_7900 w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have aux_sym_5406 : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := h_step_26621 x y h hR
    obtain ⟨h_step_54353, h_step_53439⟩ := h_step_31466 _ 6 (by norm_num) hX
    obtain ⟨h_step_33655, h_step_42107⟩ := h_step_31466 _ 4 (by norm_num) hY
    push_cast at h_step_53439 h_step_42107
    exact ⟨h_step_54353, aux_sym_5406 _ _ h_step_54353 (by omega), h_step_33655, aux_sym_5406 _ _ h_step_33655 (by omega)⟩
  have aux_sym_5187 : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, h_step_6026⟩ := aux_exists_lem_208 e aux_sym_5187 (show (12 * c : ℤ) ≠ 0 by omega)
  have aux_sym_6653 : 0 < e ^ a := pow_pos (by omega) a
  have h_step_37899 : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := aux_eq_lem_5741 w h_step_14477
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ aux_sym_7900 w (algebraMap F L W.Δ) := by
    rw [← h_step_39509]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (aux_sym_7900 v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast aux_sym_2075)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast aux_sym_2075)
  obtain ⟨σ, ζ, hσ, h_step_2941, hprim, h_step_23050⟩ :=
    h_step_32598 F L v w (e ^ a) W.Δ ϖ hvw aux_sym_6653 h_step_37899 hΔ hdk hcop h_step_26045
  have hζ := (aux_lt_lem_100 w aux_sym_6653 h_step_2941 hprim 0).1
  have aux_sym_5102 := aux_lt_lem_100 w aux_sym_6653 h_step_2941 hprim

  have h_step_29461 : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨h_step_54353, h_step_12402, -, -⟩ := hXY aux_sym_4665 aux_sym_6838 h_step_44093 hpS
    have key := lt_of_alg_hom_lem_5 w hσ h_step_47700 hζ h_step_23050 1 (2 * c) _ h_step_54353 h_step_12402
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [h_step_29461]
      intro h_step_53852
      apply h_step_6026
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_step_53852 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h_step_53852 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (aux_sym_5102 (2 * c)).2.2 hnd
    obtain ⟨h_step_48661, aux_sym_5060⟩ : ∃ h_step_48661 : (W.baseChange L).toAffine.Nonsingular (σ aux_sym_4665) (σ aux_sym_6838),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some aux_sym_4665 aux_sym_6838 h_step_44093) =
          Affine.Point.some (σ aux_sym_4665) (σ aux_sym_6838) h_step_48661 := ⟨_, Affine.Point.map_some _ h_step_44093⟩
    rw [aux_sym_5060, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ aux_sym_4665 = aux_sym_4665 := by simpa using congrFun heq 0
    have h_step_52860 : (σ ^ 1) (12 * aux_sym_4665 + (W.baseChange L).b₂) = 12 * aux_sym_4665 + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, h_step_6756, AlgEquiv.commutes, map_ofNat]
    rw [h_step_52860, Nat.cast_one, one_mul] at key
    have e1 : 12 * aux_sym_4665 + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * aux_sym_4665 + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * aux_sym_4665 + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨h_step_54353, h_step_12402, h_step_33655, h_step_4577⟩ := hXY x y h hR
      have kX := lt_of_alg_hom_lem_5 w hσ h_step_47700 hζ h_step_23050 e (2 * c) _ h_step_54353 h_step_12402
      have kY := lt_of_alg_hom_lem_5 w hσ h_step_47700 hζ h_step_23050 e (3 * c) _ h_step_33655 h_step_4577
      obtain ⟨h_step_48661, aux_sym_5060⟩ : ∃ h_step_48661 : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_step_48661 := ⟨_, Affine.Point.map_some _ h⟩
      have h_step_2694 : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_step_48661 :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← aux_sym_5060, ← map_nsmul, hR, map_zero]
      rw [aux_sym_5060, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices h_step_2274 : (σ ^ e) x = x by rw [h_step_2274]
      have h_step_49954 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, h_step_6756, AlgEquiv.commutes, map_ofNat]
      have h_step_6416 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, h_step_18231, h_step_15136, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [h_step_49954] at kX
      rw [h_step_6416] at kY
      have h_step_45670 := (h_step_26621 x y h hR).1
      have h_step_37260 := (h_step_26621 x y h hR).2
      have h_step_54363 : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using h_step_54353
      rcases he with rfl | rfl
      ·
        have h_step_40510 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_step_4711 : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_step_44035 : (2 : ℤ) ^ a ∣ 4 * c := h_step_40510.dvd_of_dvd_mul_right h_step_4711
        have h_step_16180 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun aux_sym_10106 => h_step_6026 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul aux_sym_10106 (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (aux_sym_5102 _).2.1 (by rw [h_step_29461]; push_cast; convert h_step_44035 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (aux_sym_5102 _).2.1 (by rw [h_step_29461]; exact_mod_cast hda)
        have aux_sym_10106 : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (aux_sym_5102 _).2.2 (by rw [h_step_29461]; exact_mod_cast h_step_16180)
        have h_step_40752 : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, aux_sym_10106, one_mul] at h12
          exact h12
        have aux_sym_8599 := aux_lt_lem_674 w h_step_54353 kX hX1
        have aux_sym_2906 := aux_lt_lem_674 w h_step_33655 kY h_step_40752
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_step_48661 h' h_step_24329 hp h_step_14477 h_step_28713 h_step_2694 hR' ?_ ?_).1
        · have aux_sym_7858 : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := aux_lt_lem_873 aux_sym_8599 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_step_45670] at hlt
          rw [aux_sym_7858]
          exact hlt
        · have aux_sym_7858 : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := aux_lt_lem_873 aux_sym_2906 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_step_37260] at hlt
          rw [aux_sym_7858]
          exact hlt
      ·
        have h_step_49151 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have h_step_4711 : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_step_56180 : (3 : ℤ) ^ a ∣ 3 * c := h_step_49151.dvd_of_dvd_mul_right h_step_4711
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (aux_sym_5102 _).2.1 (by rw [h_step_29461]; push_cast; exact dvd_trans h_step_56180 ⟨2, by ring⟩)
        have h_step_40752 : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (aux_sym_5102 _).2.1 (by rw [h_step_29461]; push_cast; exact dvd_trans h_step_56180 ⟨3, by ring⟩)
        have aux_sym_8599 := aux_lt_lem_674 w h_step_54353 kX hX1
        have aux_sym_2906 := aux_lt_lem_674 w h_step_33655 kY h_step_40752
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_step_48661 h h_step_24329 hp h_step_14477 h_step_28713 h_step_2694 hR ?_ ?_).1
        · have aux_sym_7858 : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := aux_lt_lem_873 aux_sym_8599 6 (by norm_num)
          rw [← map_pow, ← map_pow, h_step_45670] at hlt
          rw [aux_sym_7858]
          exact hlt
        · have aux_sym_7858 : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := aux_lt_lem_873 aux_sym_2906 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_step_37260] at hlt
          rw [aux_sym_7858]
          exact hlt

end AuxNs3019
