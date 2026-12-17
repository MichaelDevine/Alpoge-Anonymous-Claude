import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4
import Proofs.Weierstrass.WeierstrassComplexNormNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.Calculus.ComplexDerivFilter4
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392

def complexNormDef_37 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖aux_sym_10735 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma aux_sym_8781 {l : ℂ} (Λ : AuxNs420 l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.aux_sym_7333, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.aux_sym_7333, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have aux_sym_7635 := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have aux_sym_4725 := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have h_step_44196 : Λ.M 0 0 = 0 := by exact_mod_cast aux_sym_4725.2
  have aux_sym_3145 : Λ.M 0 1 = 0 := by have := aux_sym_7635.2; simp at this; exact_mod_cast this
  have hω := aux_ne_zero_lem_61 Λ.L1
  apply hω
  rw [Λ.aux_sym_7333, h_step_44196, aux_sym_3145]
  simp

lemma aux_sym_2120 {l : ℂ} (Λ : AuxNs420 l) : 0 < Λ.N := Int.natAbs_pos.mpr (aux_sym_8781 Λ)

lemma det_eq_of_complex_lem_9 {l : ℂ} (Λ : AuxNs420 l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [AuxNs420.N, Nat.cast_natAbs, Int.cast_abs]

lemma norm_le_of_complex_lem_76 {l : ℂ} (Λ : AuxNs420 l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.aux_sym_7333, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have aux_sym_8036 : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast aux_sym_8781 Λ) (aux_ne_zero_lem_61 Λ.L2)
  have := (aux_lem_10508 Λ.L1 Λ.aux_sym_10529).2 _ hmem aux_sym_8036
  rw [norm_mul, Complex.norm_intCast, ← det_eq_of_complex_lem_9] at this
  exact this

lemma aux_lem_7413 (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392

lemma of_complex_lem_706 (aux_sym_3777 : U.aux_sym_9513) {l : ℂ} (Λ : AuxNs420 l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (aux_sym_7379 l).toAffine.Nonsingular (U.aux_sym_2846 Λ.L1 (aux_decl_67 l) z) (U.aux_sym_10031 Λ.L1 z) := by
  have aux_sym_8036 : U.weierstrassComplexDef_20 Λ.L1 (aux_decl_67 l) (U.weierstrassComplexDef_29 Λ.L1 (aux_decl_67 l)) z ≠ 0 :=
    fun h => hz (((aux_sym_3777 Λ.L1 (aux_decl_67 l)).2.1 z).mp h)
  rw [← U.eq_of_complex_lem_876 Λ.L1 l Λ.aux_sym_10249]
  unfold U.weierstrassComplexDef_20 at aux_sym_8036
  split_ifs at aux_sym_8036 with h
  · exact h.2
  · exact absurd rfl aux_sym_8036

lemma aux_ne_zero_lem_863 (aux_sym_3777 : U.aux_sym_9513) (h_step_9567 : U.weierstrassComplexDef_2) {l : ℂ} (Λ : AuxNs420 l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, aux_sym_6080⟩ := h_step_9567 Λ.L1 (aux_decl_67 l / 3)
    have h := of_complex_lem_706 aux_sym_3777 Λ z hz
    have hx : U.aux_sym_2846 Λ.L1 (aux_decl_67 l) z = 0 := by simp [U.aux_sym_2846, aux_sym_6080]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [aux_sym_7379, aux_decl_67] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.aux_sym_10031 Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, aux_sym_6080⟩ := h_step_9567 Λ.L1 (aux_decl_67 l / 3 + 1)
    have h := of_complex_lem_706 aux_sym_3777 Λ z hz
    have hx : U.aux_sym_2846 Λ.L1 (aux_decl_67 l) z = 1 := by simp [U.aux_sym_2846, aux_sym_6080]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [aux_sym_7379, aux_decl_67] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.aux_sym_10031 Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392

lemma norm_le_lem_279 (L : PeriodPair) (hL : AuxNs143 L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (aux_lem_10508 L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma norm_le_of_complex_lem_20 (aux_sym_2909 : complexNormDef_37) (aux_sym_3777 : U.aux_sym_9513) (h_step_9567 : U.weierstrassComplexDef_2) {l : ℂ} (Λ : AuxNs420 l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨h_step_17229, aux_sym_2961⟩ := aux_ne_zero_lem_863 aux_sym_3777 h_step_9567 Λ
  set L := Λ.L1 with h_step_47527
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have h_step_45742 : z ∉ L.lattice := aux_lem_7413 L 10 (by norm_num)
  set P := U.weierstrassComplexDef_20 L (aux_decl_67 l) (U.weierstrassComplexDef_29 L (aux_decl_67 l)) z with hP
  have aux_sym_5181 := (aux_sym_3777 L (aux_decl_67 l)).2.1
  have hP0 : P ≠ 0 := fun h => h_step_45742 ((aux_sym_5181 z).mp h)
  have h_step_42554 : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.weierstrassComplexDef_29 L (aux_decl_67 l)).toAffine.Point :=
      AddMonoidHom.mk' (U.weierstrassComplexDef_20 L (aux_decl_67 l) (U.weierstrassComplexDef_29 L (aux_decl_67 l))) (aux_sym_3777 L (aux_decl_67 l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have aux_sym_3994 : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [aux_sym_3994]
    exact (aux_sym_5181 L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : aux_sym_10735 P = U.aux_sym_2846 L (aux_decl_67 l) z := by
    have h_step_23601 := hP0
    simp only [hP, U.weierstrassComplexDef_20] at h_step_23601 ⊢
    split_ifs at h_step_23601 ⊢ with h
    · rfl
    · exact absurd rfl h_step_23601
  have h_step_52532 : ∀ (T : (U.weierstrassComplexDef_29 L (aux_decl_67 l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖aux_sym_10735 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.eq_of_complex_lem_876 L l Λ.aux_sym_10249]; exact aux_sym_2909 l h_step_17229 aux_sym_2961
  have hx := h_step_52532 P 10 (by norm_num) h_step_42554 hP0
  rw [hxP] at hx
  have h_step_31806 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (aux_lem_22551 L Λ.aux_sym_10529 z (by rw [h_step_31806]; exact div_ne_zero (aux_ne_zero_lem_61 L) (by norm_num))
    (by rw [h_step_31806]; exact norm_le_lem_279 L Λ.aux_sym_10529)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [aux_ne_zero_lem_61 L]
    rw [h_step_31806, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have h_step_2164 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [h_step_31806, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.aux_sym_2846 L (aux_decl_67 l) z + aux_decl_67 l / 3 := by
    simp [U.aux_sym_2846]
  have aux_sym_2090 : ‖aux_decl_67 l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, aux_decl_67, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have aux_sym_9805 : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have h_step_35829 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.aux_sym_2846 L (aux_decl_67 l) z‖ + ‖aux_decl_67 l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at aux_sym_9805
  have aux_sym_2439 : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs3927

theorem AuxNs3927.aux_lem_3320 (aux_sym_2909 : complexNormDef_37) (aux_sym_3777 : U.aux_sym_9513) (h_step_9567 : U.weierstrassComplexDef_2) : aux_sym_8266.aux_sym_6392.A.complexNormDef_3 := fun _ Λ =>
  ⟨norm_le_of_complex_lem_20 aux_sym_2909 aux_sym_3777 h_step_9567 Λ, norm_le_of_complex_lem_76 Λ⟩

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392 NumberField

lemma exp_le_lem_58 (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma norm_exp_le_of_number_field_lem {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (exp_le_lem_58 _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have aux_sym_6589 : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← aux_sym_6589]
  linarith

lemma exp_le_lem_258 (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs3927

theorem AuxNs3927.aux_lem_18797 (aux_sym_2909 : complexNormDef_37) (aux_sym_3777 : U.aux_sym_9513) (h_step_9567 : U.weierstrassComplexDef_2) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_11 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, aux_sym_464⟩ := H
  have h_step_21006 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have aux_sym_1538 : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := aux_sym_8266.G.number_field_finrank_eq_lem K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast aux_sym_2120 Λ
  have h_step_7659 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have aux_sym_8602 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast aux_sym_464
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (norm_exp_le_of_number_field_lem ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ aux_decl_372 l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have h_step_41110 : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have aux_sym_10106 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ aux_decl_372 l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr aux_sym_10106
  have hA := norm_le_of_complex_lem_20 aux_sym_2909 aux_sym_3777 h_step_9567 Λ
  have h_step_2164 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 Λ.L1)
  have h_step_13056 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have aux_sym_1386 : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := norm_le_of_complex_lem_76 Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h_step_13056, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h_step_2164]
    linarith
  refine ⟨exp_le_lem_258 _ _ (by positivity) ?_, exp_le_lem_258 _ _ (by positivity) ?_⟩
  · refine aux_sym_1386.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_step_41110 2
    refine hs.trans ((mul_le_mul hN2 aux_sym_1386 (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392 NumberField

lemma norm_le_of_complex_lem_82 (L : PeriodPair) (z : ℂ) :
    ∃ aux_sym_6643 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - aux_sym_6643‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma weierstrass_norm_le_of_complex_lem_2 (L : PeriodPair) (hL : AuxNs143 L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨aux_sym_6643, hw0, aux_sym_2099⟩ := norm_le_of_complex_lem_82 L z
  have h_step_2164 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 L)
  set z' := z - aux_sym_6643
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨aux_sym_6643, hw0⟩).symm
  have h_step_6476 : ‖L.ω₁‖ ≤ ‖z'‖ := hR aux_sym_6643 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h_step_2164 h_step_6476)
  have aux_sym_446 : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := aux_sym_2099 (aux_sym_6643 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (aux_sym_6643 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := aux_lem_22551 L hL z' hz' aux_sym_446
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h_step_2164 h_step_6476) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have aux_sym_9805 : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have h_step_33485 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma aux_le_lem_521 (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma norm_le_of_complex_lem_53 (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := aux_ne_zero_lem_61 L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have aux_sym_6739 : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [aux_sym_6739]
  have h1 := aux_le_lem_521 n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392 NumberField

lemma weierstrass_norm_le_lem (L : PeriodPair) (hL : AuxNs143 L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have h_step_2164 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 L)
  have hy0 : 0 ≤ y := by linarith
  have h_step_54295 : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (norm_le_of_complex_lem_53 L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := h_step_54295 t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have aux_sym_7917 : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => weierstrass_norm_le_of_complex_lem_2 L hL _ (h_step_54295 t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := aux_sym_7917 t ht
    have h2 := aux_sym_7917 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have h_step_27836 : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have h_step_7688 := aux_sym_8266.aux_sym_6392.aux_lem_20209 φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) h_step_27836 (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h_step_7688
  rw [le_div_iff₀ hs] at h_step_7688
  exact h_step_7688

lemma weierstrass_eq_zero_of_complex_lem_3 (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (aux_sym_1134 L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [aux_sym_1134, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma eq_of_poly_complex_lem_9 (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma weierstrass_ne_of_poly_complex_lem (L : PeriodPair) (c : ℂ) (h_step_7898 : U.weierstrassComplexDef_22) (ρ : Fin 3 → ℂ)
    (h_step_6521 : aux_sym_1134 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have aux_sym_3668 : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have aux_sym_1236 : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := weierstrass_eq_zero_of_complex_lem_3 L c _ aux_sym_3668 hn2
  obtain ⟨d3, aux_sym_1252⟩ := weierstrass_eq_zero_of_complex_lem_3 L c _ aux_sym_1236 hn3
  rw [h_step_6521] at r2 aux_sym_1252
  obtain ⟨i, hi⟩ := eq_of_poly_complex_lem_9 ρ _ r2
  obtain ⟨j, hj⟩ := eq_of_poly_complex_lem_9 ρ _ aux_sym_1252
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := h_step_7898 L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma norm_exp_le_of_number_field_lem_3 {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := norm_exp_le_of_number_field_lem ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma aux_sym_7269 (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have aux_sym_4200 : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have h_step_11403 : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have aux_sym_2947 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392.AuxNs3927

open aux_sym_8266.aux_sym_6392 NumberField

lemma aux_le_lem_2934 (L : PeriodPair) (hL : AuxNs143 L) (h_step_7898 : U.weierstrassComplexDef_22) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (h_step_6521 : aux_sym_1134 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, aux_sym_8919, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h_step_32956 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp aux_sym_8919).1 (abs_le.mp aux_sym_8919).2
    linarith
  have aux_sym_7560 : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have aux_sym_4173 : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have h_step_8918 : 4 ≤ y := by linarith
  have hS := weierstrass_norm_le_lem L ⟨hy0, aux_sym_8919, hT⟩ h_step_8918
  obtain ⟨i, j, hd, aux_sym_8036⟩ := weierstrass_ne_of_poly_complex_lem L c h_step_7898 (fun k => ι (R k)) h_step_6521
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply aux_sym_8036; rw [sub_eq_zero.mp h]
  have h_step_12766 : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have aux_sym_8976 := norm_exp_le_of_number_field_lem_3 ι _ hδ
  have h_step_43670 : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have h_step_7295 : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [h_step_12766]; exact (Real.exp_le_exp.mpr (by linarith)).trans aux_sym_8976
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have aux_sym_5010 : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right h_step_7295 hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := aux_sym_7269 y ℓ hℓ aux_sym_4173
  linarith

lemma le_of_number_field_lem_93 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (aux_sym_7047 l1 r k) ≤ Height.logHeight (aux_sym_7047 l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (aux_sym_7047 l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma aux_le_lem_32 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (aux_sym_7047 l1 r) := by
  fin_cases i
  · exact le_of_number_field_lem_93 l1 r 6
  · exact le_of_number_field_lem_93 l1 r 7
  · exact le_of_number_field_lem_93 l1 r 8

end aux_sym_8266.aux_sym_6392.AuxNs3927

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs3927 NumberField

theorem AuxNs3927.aux_lem_29661 (aux_sym_2909 : complexNormDef_37) (aux_sym_3777 : U.aux_sym_9513) (h_step_9567 : U.weierstrassComplexDef_2) (h_step_7898 : U.weierstrassComplexDef_22) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := AuxNs3927.aux_lem_18797 aux_sym_2909 aux_sym_3777 h_step_9567 l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, aux_sym_464⟩ := H
  have h_step_21006 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := aux_sym_8266.G.number_field_finrank_eq_lem K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ aux_decl_372 l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast aux_sym_2120 Λ
  have h_step_7659 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have aux_sym_8602 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast aux_sym_464
  have h_step_11388 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have aux_sym_1538 : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N := by
      rw [aux_sym_8602]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right h_step_21006.le h_step_11388
    nlinarith
  constructor
  ·
    refine aux_le_lem_2934 Λ.L1 Λ.aux_sym_10529 h_step_7898 (aux_decl_67 l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.aux_sym_10249]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * aux_decl_372 l1 ≤ (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N / 3 := by
        rw [aux_sym_8602]; nlinarith
      nlinarith
  ·
    have aux_sym_514 : aux_sym_1134 Λ.L2 (aux_decl_67 l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [AuxNs420.aux_sym_3081, AuxNs420.aux_sym_7739]
    refine aux_le_lem_2934 Λ.L2 Λ.aux_sym_3014 h_step_7898 (aux_decl_67 l) ι r (Height.logHeight (aux_sym_7047 l1 r)) ℓ (aux_le_lem_32 l1 r) aux_sym_514
      hℓ he.2 ?_
    have aux_sym_6589 : Height.logHeight (aux_sym_7047 l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * aux_sym_284 l1 Λ.N := by
      rw [div_le_iff₀ h_step_21006] at hh; linarith
    nlinarith

theorem AuxNs3927.aux_lem_3250 (hf : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_7 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.aux_sym_464
  have hN := norm_le_of_complex_lem_76 Λ
  have aux_sym_6804 : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have h_step_13056 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 Λ.L2)
  have h_step_2164 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_61 Λ.L1)
  have hA := (aux_lem_10508 Λ.L2 Λ.aux_sym_3014).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have h_step_17356 : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [aux_ne_zero_lem_61 Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (aux_sym_5701 : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ aux_sym_5701 * ‖Λ.L2.ω₁‖ →
      aux_sym_5701 ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b aux_sym_5701 h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ aux_sym_5701 :=
      le_of_mul_le_mul_right h1 h_step_13056
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have aux_sym_6612 := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.aux_sym_7333]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact aux_sym_6612.1
  · exact aux_sym_6612.2
  · exact r1.1
  · exact r1.2

end aux_sym_8266.aux_sym_6392

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.AuxNs3927

theorem aux_lem_27148 (aux_sym_2909 : complexNormDef_37) : aux_sym_8266.aux_sym_6392.A.complexNormDef_3 := aux_lem_3320 aux_sym_2909 aux_lem_31045 aux_lem_18034

theorem aux_lem_20252 (aux_sym_2909 : complexNormDef_37) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_11 := aux_lem_18797 aux_sym_2909 aux_lem_31045 aux_lem_18034

theorem aux_lem_889 (aux_sym_2909 : complexNormDef_37) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_5 := aux_lem_29661 aux_sym_2909 aux_lem_31045 aux_lem_18034 aux_lem_17107

theorem aux_lem_20212 (aux_sym_2909 : complexNormDef_37) : aux_sym_8266.aux_sym_6392.A.numberFieldRingHomComplexDef_7 := aux_lem_3250 (aux_lem_889 aux_sym_2909)

end aux_sym_8266.aux_sym_6392
