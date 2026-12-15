import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs52MatrixLinearLe

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
namespace WittSubspaceAlgebraNs
open _root_.NumberField MvPolynomial Arithmetic2.V.EffectiveForm

section Algebra
variable {F : Type} [Field F] [CharZero F]

theorem witt_subspace_eq_of_mvpoly_poly_lem_332 {ι : Type} (e : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (fun i => (e i : F)) f = ((aeval e f : ℚ) : F) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem witt_subspace_eq_of_mvpoly_poly_lem_424 {ι : Type} [Fintype ι] (e v : ι → ℚ) (f : MvPolynomial ι ℤ) :
    mvpolyPolyDerivDef_50 (fun i => (e i : F)) (fun i => (v i : F)) f = ((mvpolyPolyDerivDef_50 e v f : ℚ) : F) := by
  simp only [mvpolyPolyDerivDef_50, witt_subspace_eq_of_mvpoly_poly_lem_332, Rat.cast_sum, Rat.cast_mul]

theorem witt_subspace_le_of_mvpoly_poly_lem_64 (w : AbsoluteValue F ℝ) {p n : ℕ}
    (zmodDef_48 : ∀ t : ℚ, w (t : F) = ((padicNorm p t : ℚ) : ℝ) ^ n) {ι : Type} [Fintype ι] (e v : ι → ℚ)
    (f : MvPolynomial ι ℤ) {c : ℚ} (hc : 0 ≤ c)
        (h : padicNorm p (mvpolyPolyDerivDef_50 e v f) ≤ padicNorm p (aeval e f) * c) :
    w (mvpolyPolyDerivDef_50 (fun i => (e i : F)) (fun i => (v i : F)) f) ≤ (c : ℝ) ^ n * w
        (aeval (fun i => (e i : F)) f) := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_424, witt_subspace_eq_of_mvpoly_poly_lem_332, zmodDef_48, zmodDef_48, ← mul_pow]
  refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ n
  rw [mul_comm]
  exact_mod_cast h

end Algebra

theorem deriv_eq_lem_134 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a : ι) : mvpolyPolyDerivDef_50 y u
    (X a) = u a := by
  classical
  simp [mvpolyPolyDerivDef_50, pderiv_X, Pi.single_apply]

theorem witt_subspace_eq_lem_1510 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (a b : ι) :
    mvpolyPolyDerivDef_50 y u (X a - X b) = u a - u b := by
  rw [← deriv_eq_lem_134 y u a, ← deriv_eq_lem_134 y u b]
  simp only [mvpolyPolyDerivDef_50, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem witt_subspace_eq_lem_104 {ι A : Type} [Fintype ι] [CommRing A] (y u : ι → A) (i : ι) :
    mvpolyPolyDerivDef_50 y u (C 1 + X i) = u i := by
  rw [← deriv_eq_lem_134 y u i]
  simp only [mvpolyPolyDerivDef_50, map_add, pderiv_C, zero_add]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ g g' P P).1 h hP

theorem mvpoly_poly_inj_le_lem_8 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_eq_lem_836 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} (i j : σ) : Bounded2 2
    (X i - X j : MvPolynomial σ ℤ) := by
  rw [sub_eq_add_neg]
  exact (witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ 1 1 (X i) (-X j)).2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 i)
      ((witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ 1 1 (X j) 0).2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 j))

theorem mvpoly_poly_prop_lem_204 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CombinatoricsGraphNs518) {σ : Type} (i : σ) : Bounded2 2
    (C 1 + X i : MvPolynomial σ ℤ) :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ 1 1 (C 1) (X i)).2.2.2.2.2.1 ((witt_subspace_eq_of_mvpoly_poly_lem_350 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num))
      (mvpoly_poly_inj_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 i)

theorem core_arithmetic_le_lem_104 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : G (g + 2) ≤ G' g ∧ G (g + 2) * G
    (g + 2) ≤ G' g := by
  have h1 : g + 2 ≤ G^[1] g := by simpa using h.1.witt_subspace_le_lem_236 g
  have h2 : G (g + 2) ≤ G^[2] g := h.1.abelian_heights_le_lem_2 h1
  exact ⟨h.le h2 (by norm_num), h.le (h.1.tensor_liouville_le_lem_8 h2 h2) (by norm_num)⟩

theorem polynomial_rings_dvd_of_abs_lem (B : ℕ) : ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (polynomial_rings_dvd_of_abs_lem B k) _).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem witt_subspace_prop_lem_360 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (hz : ∀ b, IsIntegral ℤ (z b)) (i : Fin d) :
    IsIntegral ℤ (MatrixLinearNs188.coeffDef_2 z i) := by
  have h : (∏ a, (Polynomial.X - Polynomial.C (z a))) =
      (∏ a, (Polynomial.X - Polynomial.C (⟨z a, hz a⟩ : integralClosure ℤ F))).map
        (algebraMap (integralClosure ℤ F) F) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] <;> rfl
  rw [MatrixLinearNs188.coeffDef_2, h, Polynomial.coeff_map]
  exact (Polynomial.coeff _ _ : integralClosure ℤ F).2

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open _root_.NumberField MvPolynomial Arithmetic2.V.EffectiveForm
    ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs

theorem poly_eq_lem_140 : MatrixLinearNs188.WittSubspaceAlgebraNs := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 card_le_lem_860 radical core_arithmetic_prop_of_prime_lem_8 strict G G' hG speed g d m F _ _ τ z R e v a matrix_linear_eq_lem_5466 hinj hint
      h_integral_hyp_2 he core_arithmetic_eq_lem_15176 h_step_hyp_10612
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at core_arithmetic_eq_lem_15176
  have h_mem_hyp_2266 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_mem_hyp_2266]
  obtain ⟨h_eq_hyp_8844, h_nat_deg_eq_hyp_30⟩ := core_arithmetic_le_lem_104 hG g
  have val_fld_3474 : g + 2 + 2 ≤ G (g + 2) := hG.1.witt_subspace_le_lem_236 _
  have hB0 : 0 < G (g + 2) := by omega
  obtain ⟨h_step_hyp_35734, normSumDef_16, hw, -⟩ := card_le_lem_860 F
  apply ArtinGaloisNs1054.WittSubspaceNs52.witt_subspace_eq_of_fin_place_lem_34
  intro w
  obtain ⟨hn, zmodDef_48, -, -⟩ := hw w
  obtain ⟨p, h_eq_hyp_6708⟩ : ∃ p, h_step_hyp_35734 w = p := ⟨_, rfl⟩
  rw [h_eq_hyp_6708] at zmodDef_48
  have := Fact.mk p.2
  have h_abs_le_hyp_192 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k => by
    simpa using ArtinGaloisNs1054.WittSubspaceNs52.core_arithmetic_le_of_prime_lem_36 (F := F) zmodDef_48 (padicNorm.of_nat (p := (p
        : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (G' g).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (core_arithmetic_prop_of_prime_lem_8 _ hB0).2 F w.1 hw1
    have h_eq_hyp_5626 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ normSumDef_16 w := zmodDef_48
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w.1 (mvpolyPolyDerivDef_50 (MatrixLinearNs188.coeffDef_2 z) (MatrixLinearNs188.polyCoeffSumDef z β) f) ≤ ((1 : ℚ) : ℝ) ^ normSumDef_16 w * w.1
            (aeval (MatrixLinearNs188.coeffDef_2 z) f) := by
      intro f hf
      rw [he, core_arithmetic_eq_lem_15176]
      have h := h_step_hyp_10612 f (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 h_eq_hyp_8844 hf) p p.2
      rw [if_pos (Or.inl hA)] at h
      exact witt_subspace_le_of_mvpoly_poly_lem_64 w.1 h_eq_hyp_5626 e v f zero_le_one h
    have hs := speed (g + 2) d F w.1 _ _ z β (X a) 1 (by omega)
        (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega) (mvpoly_poly_inj_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 a)) hT
      hinj (by positivity) hΛ (by rw [one_mul, aeval_X]; exact
                                    ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 (hint a) w)
    rw [one_mul, deriv_eq_lem_134, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := (polynomial_rings_dvd_of_abs_lem (G (g + 2)) (G (g + 2))).trans
        (Nat.factorial_dvd_factorial h_nat_deg_eq_hyp_30)
    have heq : ((G' g).factorial : F) * β a =
        (c : F) * (((G (g + 2)).factorial : F) ^ G (g + 2) * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_abs_le_hyp_192 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have matrix_linear_eq_lem_7668 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_dvd_hyp_62 : ¬ (p : ℕ) ∣ (G' g).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using ArtinGaloisNs1054.WittSubspaceNs52.witt_subspace_lt_of_padic_norm_lem (F := F) zmodDef_48 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have core_arithmetic_eq_lem_7230 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 → w'
      ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h_mem_hyp_2266]
    obtain ⟨hn', h_mvpoly_poly_hyp_94, -, -⟩ := hw w'
    have hq' : h_step_hyp_35734 w' = p := by
      by_contra coeff_ne_zero_of_val_lem
      have := Fact.mk (h_step_hyp_35734 w').2
      have h1 := h_mvpoly_poly_hyp_94 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => coeff_ne_zero_of_val_lem (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_mvpoly_poly_hyp_94
    have core_arithmetic_le_lem_1142 : normSumDef_16 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ normSumDef_16 w' := h_mvpoly_poly_hyp_94
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h_eq_hyp_4464 : ∀ k : ℕ, k ∣ (G' g).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_dvd_hyp_62 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ G' g → w'.1 (k : F) = 1 := fun k hk h_le_hyp_13218 =>
      h_eq_hyp_4464 k (Nat.dvd_factorial hk h_le_hyp_13218)
    have val_fld_5822 : MatrixLinearNs188.ArtinGaloisNs2378 w'.1 (G (g + 2)) 1 := by
      have hT := (core_arithmetic_prop_of_prime_lem_8 _ hB0).2 F w'.1 hw1
      rwa [h_eq_hyp_4464 _ (Nat.factorial_dvd_factorial h_eq_hyp_8844)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ normSumDef_16 w' with h_step_hyp_40176
    have h_le_hyp_6862 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ f, Bounded2 (G (g + 2)) f →
        w'.1 (mvpolyPolyDerivDef_50 (MatrixLinearNs188.coeffDef_2 z) (MatrixLinearNs188.polyCoeffSumDef z β) f) ≤ Λ * w'.1 (aeval (MatrixLinearNs188.coeffDef_2 z) f) := by
      intro f hf
      rw [he, core_arithmetic_eq_lem_15176]
      have h := h_step_hyp_10612 f (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 h_eq_hyp_8844 hf) p p.2
      refine witt_subspace_le_of_mvpoly_poly_lem_64 w'.1 hv' e v f (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := speed (g + 2) d F w'.1 1 Λ z β (X a₁ - X b₁) (z a₁ - z b₁)⁻¹ (by omega)
        (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega) (mvpoly_poly_eq_lem_836 witt_subspace_eq_of_mvpoly_poly_lem_350 a₁ b₁)) val_fld_5822 hinj h_le_hyp_6862.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, witt_subspace_eq_lem_1510, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := witt_subspace_prop_lem_360 z hint i
        rwa [he] at h
      have h := ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 hc w'
      rw [h_mvpoly_poly_hyp_94] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) core_arithmetic_le_lem_1142).1 h
    have h_step_hyp_54946 : ∀ i, w'.1 (MatrixLinearNs188.polyCoeffSumDef z β i) ≤ 1 := by
      intro i
      rw [core_arithmetic_eq_lem_15176]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_eq_hyp_7176 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · have h := h_step_hyp_10612 (X i) (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega) (mvpoly_poly_inj_le_lem_8 witt_subspace_eq_of_mvpoly_poly_lem_350 i)) p p.2
          rw [if_pos (Or.inr (by simpa using h1))] at h
          simpa [deriv_eq_lem_134, h1] using h
        · have hlt : padicNorm (p : ℕ) (e i) < 1 := lt_of_le_of_ne (he1 i) h1
          have h_step_hyp_19634 : padicNorm (p : ℕ) (1 + e i) = 1 := by
            rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact (ne_of_lt hlt).symm),
                padicNorm.one]
            exact max_eq_left hlt.le
          have h := h_step_hyp_10612 (C 1 + X i)
              (witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_eq_of_mvpoly_poly_lem_350 (by omega) (mvpoly_poly_prop_lem_204 witt_subspace_eq_of_mvpoly_poly_lem_350 i)) p p.2
          have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval e (C 1 + X i : MvPolynomial (Fin d) ℤ) = 1 + e i := by simp
          rw [matrix_linear_eq_of_mvpoly_poly_lem_12, if_pos (Or.inr h_step_hyp_19634), h_step_hyp_19634, witt_subspace_eq_lem_104] at h
          simpa using h
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_eq_hyp_7176)
    have polynomial_rings_eq_lem_774 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) core_arithmetic_le_lem_1142
    have hlt := strict F w'.1 d Λ z β hw1 polynomial_rings_eq_lem_774 (fun k hk abs_exists_lem_270 => hunit k hk (by omega))
      (fun b => ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 (hint b) w') h_step_hyp_54946 hdiff a
    have h_step_hyp_24542 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_mvpoly_poly_hyp_94 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_step_hyp_40176]
      simpa using h
    rw [map_mul, h_step_hyp_24542]
    exact (inv_mul_lt_iff₀ h_le_hyp_6862).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R h_integral_hyp_2 p.2 matrix_linear_eq_lem_7668 core_arithmetic_eq_lem_7230 w hwp
  rw [← h_mem_hyp_2266] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_abs_le_hyp_192 _)).trans hle

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
