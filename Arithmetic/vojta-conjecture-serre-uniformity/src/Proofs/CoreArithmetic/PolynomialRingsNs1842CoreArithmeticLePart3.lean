import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeightsLe
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels

namespace CoreArithmeticNs350

theorem core_arithmetic_le_lem_3732 {h : ℕ} (x : ℕ) (hh : 0 < h) : 1 ≤ tower h x := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact Nat.one_le_two_pow

theorem log_abs_le_lem_180 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h1 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 := Real.log_lt_log (by exact_mod_cast hN) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : ((Nat.log 2 N : ℝ) + 1) * Real.log 2 ≤ Nat.log 2 N + 1 :=
    mul_le_of_le_one_right (by positivity) h3.le
  linarith

theorem core_arithmetic_le_lem_2108 {g B S C l : ℕ} (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) :
    g * B + g + (4 * g + 2) * (l + 1) + 1 ≤ S * (C + l + 3) * B := by
  have h1 : (4 * g + 2) * (l + 3) * B ≤ S * (C + l + 3) * B :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hS (by omega))
  have h2 : (4 * g + 2) * (l + 1) ≤ (4 * g + 2) * (l + 1) * B := Nat.le_mul_of_pos_right _ hB
  have h3 : g ≤ g * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem core_arithmetic_le_lem_1908 {B S C l E : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hE : S * (C + l + 3) * B ≤ E) : B + C ≤ E := by
  have h1 : (C + l + 3) * B ≤ S * (C + l + 3) * B := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hS
  have h2 : C ≤ C * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem core_arithmetic_le_lem_4474 {B S C l E : ℕ} (hB : 1 ≤ B) (hE : S * (C + l + 3) * B ≤ E) : S ≤ E := by
  have h1 : S ≤ S * (C + l + 3) := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans ((Nat.le_mul_of_pos_right _ hB).trans hE)

theorem core_arithmetic_le_lem_3794 {m g B S C l E : ℕ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) (hE : S * (C + l + 3) * B ≤ E) :
    m * B ≤ E := by
  have := core_arithmetic_le_lem_2108 (C := C) (l := l) hB hS
  exact (Nat.mul_le_mul_right B hm).trans
    ((Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))).trans (this.trans hE))

theorem log_le_lem_1372 {m g B S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * B ≤ E) (hd : 1 ≤ d) (hL : 0 ≤ L) (h_step_hyp_7750 : 0 ≤ ℓ) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (B * (d * (1 + Real.log d) ^ B + L) + d) / d + (4 * g + 2) * ℓ + 1 ≤
      E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h_step_hyp_35208 : B ≤ E := (Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (by omega))).trans hE
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc h_step_hyp_35208
  have h_le_hyp_11368 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX h_le_hyp_11368
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : (m : ℝ) * (B * (d * Y + L) + d) / d = m * B * Y + m * B * (L / d) + m := by
    field_simp
  rw [e1]
  have h_norm_lt_hyp_26 : ((g * B + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by exact_mod_cast (core_arithmetic_le_lem_2108 hB hS).trans hE
  have h_abs_le_hyp_60 : ((m * B : ℕ) : ℝ) ≤ E := by exact_mod_cast core_arithmetic_le_lem_3794 hm hB hS hE
  push_cast at h_norm_lt_hyp_26 h_abs_le_hyp_60
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h_eq_hyp_5348 : 0 ≤ L / d := div_nonneg hL h_lt_hyp_842.le
  have a1 : (m : ℝ) * B * Y ≤ g * B * X := by gcongr
  have a2 : (m : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right h_abs_le_hyp_60 h_eq_hyp_5348
  have hK : (0 : ℝ) ≤ g + (4 * g + 2) * (l + 1) + 1 := by positivity
  have a3 : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ (g + (4 * g + 2) * (l + 1) + 1) * X := by
    have : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
    exact (by linarith : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ g + (4 * g + 2) * (l + 1) + 1).trans
      (le_mul_of_one_le_right hK hX1)
  have polynomial_rings_le_lem_1128 : ((g : ℝ) * B + g + (4 * g + 2) * (l + 1) + 1) * X ≤ E * X :=
    mul_le_mul_of_nonneg_right h_norm_lt_hyp_26 (by linarith)
  nlinarith

theorem log_le_lem_1238 {B S C l E d : ℕ} {L ℓ : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hC : 1 ≤ C) (hE : S * (C + l + 3) * B ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) :
    (S : ℝ) * ((B * (d * (1 + Real.log d) ^ B + L) + d) / d + ℓ + 1) ≤ E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : S * B ≤ E := le_trans (by nlinarith [Nat.mul_le_mul_left (S * B) (show 1 ≤ C + l + 3 by omega)]) hE
  have h2 : S * (B + l + 3) ≤ E := by
    have : B + l + 3 ≤ (C + l + 3) * B := by nlinarith
    exact le_trans (by nlinarith [Nat.mul_le_mul_left S this]) hE
  have h_step_hyp_35208 : B ≤ E := le_trans (Nat.le_mul_of_pos_left B hS) h1
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc h_step_hyp_35208
  have h_le_hyp_11368 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX h_le_hyp_11368
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : ((B : ℝ) * (d * Y + L) + d) / d = B * Y + B * (L / d) + 1 := by
    field_simp
  rw [e1]
  have h_eq_hyp_8490 : (S : ℝ) * B ≤ E := by exact_mod_cast h1
  have h2' : (S : ℝ) * (B + l + 3) ≤ E := by exact_mod_cast h2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have h_eq_hyp_5348 : 0 ≤ L / d := div_nonneg hL h_lt_hyp_842.le
  have a1 : (S : ℝ) * B * Y ≤ S * B * X := by gcongr
  have a2 : (S : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right h_eq_hyp_8490 h_eq_hyp_5348
  have a3 : (S : ℝ) * (ℓ + 2) ≤ S * (l + 3) * X :=
    (mul_le_mul_of_nonneg_left (by linarith) hS0).trans (le_mul_of_one_le_right (by positivity) hX1)
  have polynomial_rings_le_lem_1128 : (S : ℝ) * (B + l + 3) * X ≤ E * X := mul_le_mul_of_nonneg_right h2' (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_4068 {m g T S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hT : 1 ≤ T) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * T ≤ E) (hd : 1 ≤ d) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (L + T) / d + (4 * g + 2) * ℓ + 1 ≤ m * (L / d) + E := by
  have e1 : (m : ℝ) * (L + T) / d = m * (L / d) + m * T / d := by ring
  rw [e1]
  have h1 : (m : ℝ) * T / d ≤ m * T := div_le_self (by positivity) (by exact_mod_cast hd)
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h2 : (m : ℝ) * T ≤ g * T := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg T)
  have h_norm_lt_hyp_26 : ((g * T + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by
    exact_mod_cast (core_arithmetic_le_lem_2108 (C := C) hT hS).trans hE
  push_cast at h_norm_lt_hyp_26
  have h3 : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

theorem core_arithmetic_le_lem_3240 {B B' d : ℕ} {L : ℝ} (h : B ≤ B') (hd : 1 ≤ d) (hL : 0 ≤ L) :
    logDef_40 B d L ≤ logDef_40 B' d L := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold logDef_40
  have : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ B' := pow_le_pow_right₀ hc h
  have h0 : (0 : ℝ) ≤ L / d + (1 + Real.log d) ^ B := by positivity
  exact mul_le_mul (by exact_mod_cast h) (by linarith) h0 (Nat.cast_nonneg _)

variable {B S C N E E' : ℕ → ℕ}

theorem core_arithmetic_eq_of_log_lem_2 (hB : ∀ g, 1 ≤ B g) (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : WittSubspaceNs612 (fun g _ => B g + C g) fun g m d L =>
      m * (B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    WittSubspaceNs612 (fun g _ => E g) fun g _ d L => logDef_40 (E g) d L := by
  intro g P T m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T m k r f p q hF hD hP hq F y hy).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178
    (core_arithmetic_le_lem_1908 (hB g) (by have := hS g; omega) (hE g))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact log_le_lem_1372 (by have := hF.2.1; omega) (hB g) (hS g) (hE g) Module.finrank_pos (AbelianHeightsNs32.discr_log_abs_le_lem_36 F)
    (Real.log_natCast_nonneg _) (log_abs_le_lem_180 _)

theorem abelian_heights_eq_lem_20 {Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop} (hB : ∀ g, 1 ≤ B g) (hC : ∀ g, 1 ≤ C g)
    (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : IsWittSubspacePropPred18 Q S (fun g _ => B g + C g) fun g d L =>
      S g * ((B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + Real.log (N g) + 1)) :
    IsWittSubspacePropPred18 Q E (fun g _ => E g) fun g d L => logDef_40 (E g) d L := by
  intro g P T m f hF hQ hI F _ _ y hy
  have hS₁ : 1 ≤ S g := by have := hS g; omega
  refine (h g P T m f hF hQ hI F y hy).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (core_arithmetic_le_lem_1908 (hB g) hS₁ (hE g)))
    fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_4474 (hB g) (hE g))) (AbelianHeightsNs32.abelian_heights_le_lem_446 P y)
  · exact log_le_lem_1238 (hB g) hS₁ (hC g) (hE g) Module.finrank_pos (AbelianHeightsNs32.discr_log_abs_le_lem_36 F)
      (log_abs_le_lem_180 _)

theorem core_arithmetic_eq_of_mono_lem_4 (hE : ∀ g, E g ≤ E' g) (h : IsArtinGaloisEqPred1506 (fun g _ => E g) fun g d L => logDef_40 (E g) d L) :
    IsArtinGaloisEqPred1506 (fun g _ => E' g) fun g d L => logDef_40 (E' g) d L := by
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 F x hx hxb).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178 (hE g))
    fun hH => hH.trans (core_arithmetic_le_lem_3240 (hE g) Module.finrank_pos (AbelianHeightsNs32.discr_log_abs_le_lem_36 F))

theorem core_arithmetic_eq_lem_20108 {T : ℕ → ℕ → ℕ} (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : WittSubspaceNs612 (fun g d => T g d + C g) fun g m d L => m * (L + T g d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    DivisorialModels.IsMvpolyPolyLogHeightLePred6 E := by
  intro g P T' m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T' m k r f p q hF hD hP hq F y hy).imp (Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390.abelian_heights_prop_lem_178
    (core_arithmetic_le_lem_1908 (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact core_arithmetic_le_lem_4068 (by have := hF.2.1; omega) (hT g _) (hS g) (hE g _) Module.finrank_pos (log_abs_le_lem_180 _)

end CoreArithmeticNs350

open CoreArithmeticNs350 in
theorem core_arithmetic_le_lem_5308 : PolynomialRingsNs1842.CoreArithmeticNs350 := by
  intro hT
  have hB : ∀ g, 1 ≤ polynomialRingsDef_674 g := fun g => by unfold polynomialRingsDef_674; exact core_arithmetic_le_lem_3732 _ (by norm_num)
  have hC : ∀ L, 1 ≤ size L := fun L => by unfold size; exact Nat.one_le_two_pow
  unfold IsCoreArithmeticExistsPred522 IsArtinGaloisEqPred1860 IsArtinGaloisEqPred1256
  dsimp only
  exact ⟨core_arithmetic_eq_of_log_lem_2 (S := fun g => size (depth g)) (C := fun g => size (count_2 g + 1)) (N := fun g => polynomialRingsDef_502 g) hB
      (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    abelian_heights_eq_lem_20 (S := fun g => size (depth g)) (C := fun g => size (count_2 g + 1)) (N := fun g => polynomialRingsDef_502 g) hB
      (fun _ => hC _) (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    core_arithmetic_eq_of_mono_lem_4 (E := fun g => artinGaloisDef_874 ((g + 2) ^ 2)) fun g => (hT g 0).2.2.2⟩

end Arithmetic2.PolynomialRingsNs1842
