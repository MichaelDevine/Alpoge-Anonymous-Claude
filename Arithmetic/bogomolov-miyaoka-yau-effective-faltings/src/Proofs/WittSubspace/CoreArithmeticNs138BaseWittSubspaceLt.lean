module
public import Proofs.WittSubspace.CoreArithmeticNs138Matrix532
public import Proofs.ArtinGalois.ArtinGaloisNs2960Le128
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2960SumLt4

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
open NumberField IsDedekindDomain Arithmetic2.One Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace WittSubspaceBaseNs

section Base
variable {L : Type} [Field L] [NumberField L]

def IsWittSubspaceLtPred8 (w : CoreArithmeticInjNs2 L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 / (nat_deg_exists_lem w (q : L) : ℝ)), by positivity⟩

theorem witt_subspace_ne_zero_lem_34 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : 1 < IsWittSubspaceLtPred8 w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast ArtinGaloisNs540.val_lt_lem_2 hw))

theorem witt_subspace_eq_lem_2844 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    w.adicAbv (witt_subspace_ne_zero_lem_34 hw) y = (q : ℝ) ^ (-matrix_linear_eventually_lem_124 w q y) := by
  have core_arithmetic_eq_lem_15176 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (witt_subspace_ne_zero_lem_34 hw)) (w.valuation L y) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow]
  have h1 : (WithZero.unzero core_arithmetic_eq_lem_15176).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero core_arithmetic_eq_lem_15176]
    rfl
  rw [h1, show ((IsWittSubspaceLtPred8 w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (nat_deg_exists_lem w (q : L) : ℝ)) from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [matrix_linear_eventually_lem_124, nat_deg_exists_lem]
  push_cast
  ring

end Base

section MatrixLinearNs760
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def wittSubspaceDef_48 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : AbsoluteValue F ℝ :=
  (w.adicAbv (witt_subspace_ne_zero_lem_34 hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem witt_subspace_eq_lem_2406 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    wittSubspaceDef_48 ψ hw y = (q : ℝ) ^ (-matrix_linear_eventually_lem_124 w q (ψ y)) :=
  witt_subspace_eq_lem_2844 hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem witt_subspace_eq_lem_1084 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : IsNonarchimedean (wittSubspaceDef_48 ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (witt_subspace_ne_zero_lem_34 hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem padic_norm_eq_lem_2 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) (z : ℚ) :
    wittSubspaceDef_48 ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (nat_deg_exists_lem w (q : L) : ℝ) ≠ 0 := by exact_mod_cast (ArtinGaloisNs540.val_lt_lem_2 hw).ne'
  rw [witt_subspace_eq_lem_2406 ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, matrix_linear_eventually_lem_124, ArtinGaloisNs2968.padic_val_eq_lem_24 hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem log_eq_lem_144 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (wittSubspaceDef_48 ψ hw y) = matrix_linear_eventually_lem_124 w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [witt_subspace_eq_lem_2406 ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end MatrixLinearNs760

theorem witt_subspace_le_lem_402 (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤ max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith


section Below
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem witt_subspace_eq_of_val_lem {ψ : F →ₐ[ℚ] L} {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {P : CoreArithmeticInjNs2 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    matrix_linear_eventually_lem_124 w q (ψ y) = (nat_deg_exists_lem P y : ℝ) / (nat_deg_exists_lem P (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have h_val_ne_zero_hyp_6 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have nat_deg_lt_fld_2 : π ≠ 0 := (Valuation.ne_zero_iff _).1 h_val_ne_zero_hyp_6
  have h_ne_zero_hyp_992 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 nat_deg_lt_fld_2
  have key : ∀ z : F, z ≠ 0 → nat_deg_exists_lem w (ψ z) = nat_deg_exists_lem P z * nat_deg_exists_lem w (ψ π) := by
    intro z hz
    have h_step_hyp_30824 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ nat_deg_exists_lem P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ nat_deg_lt_fld_2)
    have diff_on_diff_exists_lem_8 : WithZero.log (P.valuation F (z / π ^ nat_deg_exists_lem P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div h_step_hyp_30824 (zpow_ne_zero _ h_val_ne_zero_hyp_6), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [nat_deg_exists_lem]
    have h_val_hyp_196 : P.valuation F (z / π ^ nat_deg_exists_lem P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), diff_on_diff_exists_lem_8, WithZero.exp_zero]
    have hwu := (ArtinGaloisNs540.val_iff_lem_70 hP hu).1 h_val_hyp_196
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have h_val_hyp_266 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_992
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ h_val_hyp_266),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show nat_deg_exists_lem w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show nat_deg_exists_lem w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have h_val_lt_hyp_6 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < nat_deg_exists_lem w (ψ π) := ArtinGaloisNs668.artin_galois_lt_of_val_lem w h_ne_zero_hyp_992 ((hP π).1 h_val_lt_hyp_6)
  have hq : nat_deg_exists_lem w (q : L) = nat_deg_exists_lem P (q : F) * nat_deg_exists_lem w (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [matrix_linear_eventually_lem_124, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem witt_subspace_lt_of_val_lem {ψ : F →ₐ[ℚ] L} {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {P : CoreArithmeticInjNs2 F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < nat_deg_exists_lem P (q : F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (ArtinGaloisNs540.ideal_val_iff_lem w q).2 hw.2
  exact ArtinGaloisNs668.artin_galois_lt_of_val_lem P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem witt_subspace_le_lem_1288 (ψ : F →ₐ[ℚ] L) {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {y : F} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    linearRecurrenceDef_36 (matrix_linear_eventually_lem_124 w q) (ψ y) ≤ max (matrix_linear_eventually_lem_124 w q (ψ y)) (matrix_linear_eventually_lem_124 w q (ψ (1 - y))) := by
  unfold linearRecurrenceDef_36
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply witt_subspace_le_lem_402
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : wittSubspaceDef_48 ψ hw y < 1 := by
    rw [witt_subspace_eq_lem_2406 ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : wittSubspaceDef_48 ψ hw (1 - y) < 1 := by
    rw [witt_subspace_eq_lem_2406 ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := witt_subspace_eq_lem_1084 ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end Below

end WittSubspaceBaseNs

open WittSubspaceBaseNs in
theorem witt_subspace_lt_lem_30 : WittSubspaceBaseNs := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 h_step_hyp_44144 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have core_arithmetic_exists_lem_828 : 0 < d := hd ▸ Module.finrank_pos
  have log_height_finrank_le_lem_62 := padic_norm_eq_lem_2 ψ hw
  set A := wittSubspaceDef_48 ψ hw with hA
  have h_mem_hyp_3892 : ∀ f ∈ 𝒮, A (polynomialRingsDef_630 (coeffDef_90 d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [log_height_finrank_le_lem_62]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 h_step_hyp_44144 (Or.inl (witt_subspace_eq_lem_1084 ψ hw)) h_mem_hyp_3892
  have h_step_hyp_8388 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = matrix_linear_eventually_lem_124 w q (ψ x₀) := log_eq_lem_144 ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = matrix_linear_eventually_lem_124 w q (ψ (1 - x₀)) := log_eq_lem_144 ψ hw h_step_hyp_8388
  have lc : -Real.logb q (A (MatrixLinearNs108 x₀ u)) = matrix_linear_eventually_lem_124 w q (ψ (MatrixLinearNs108 x₀ u)) := log_eq_lem_144 ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos h_step_hyp_8388
  have pc : 0 < A (MatrixLinearNs108 x₀ u) := A.pos hs
  have hcusp := witt_subspace_le_lem_1288 ψ hw hx0 hx1
  have artin_galois_exists_of_submodule_matrix_lem : Real.logb q (min (A x₀) (A (1 - x₀))) ≤ -max (matrix_linear_eventually_lem_124 w q (ψ x₀)) (matrix_linear_eventually_lem_124 w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (matrix_linear_eventually_lem_124 w q (ψ x₀)) (matrix_linear_eventually_lem_124 w q (ψ (1 - x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun h_diff_hyp_96 => ?_, fun h_diff_hyp_96 ρ hρ hcong zmodDef_48 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, log_height_finrank_le_lem_62, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero), padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg polynomial_rings_eq_lem_1442.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have diff_on_diff_exists_lem_8 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow, Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow polynomial_rings_eq_lem_1442 hq.ne'] at diff_on_diff_exists_lem_8
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 h_diff_hyp_96 log_height_finrank_le_lem_62
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, witt_subspace_eq_lem_2406 ψ hw hx0]
      simp [matrix_linear_eventually_lem_124, nat_deg_exists_lem, zmodDef_48]
    have hlt := (h2 q hw.1 h_diff_hyp_96 log_height_finrank_le_lem_62).2 ρ hρ hcong hA1
    have hpos : 0 < matrix_linear_eventually_lem_124 w q (ψ (MatrixLinearNs108 x₀ u)) := by
      rw [hA, witt_subspace_eq_lem_2406 ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have h_eq_hyp_1520 : (0 : ℝ) < nat_deg_exists_lem P (q : F) := by exact_mod_cast witt_subspace_lt_of_val_lem hw hP
    rw [witt_subspace_eq_of_val_lem hw hP hs] at hpos ⊢
    have hPs : 0 < nat_deg_exists_lem P (MatrixLinearNs108 x₀ u) := by exact_mod_cast (div_pos_iff_of_pos_right h_eq_hyp_1520).1 hpos
    have h_le_hyp_2632 : (1 : ℝ) ≤ nat_deg_exists_lem P (MatrixLinearNs108 x₀ u) := by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h_le_hyp_2632 h_eq_hyp_1520.le

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
