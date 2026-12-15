import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2314

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem artin_galois_exists_lem_8 (polynomial_rings_eq_lem_148 : IsAlgClosed Ω) (hs : ∃ c : Ω, c ≠ 0 ∧ b c < 1) (r s : ℝ≥0) (h : r < s) :
    ∃ c : Ω, r < b c ∧ b c < s := by
  obtain ⟨t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284⟩ := hs
  have hs0 : 0 < s := zero_le.trans_lt h
  have hbt : 0 < b t := pos_iff_ne_zero.2 ((map_ne_zero b).2 matrix_linear_exists_lem_1318)
  rcases eq_zero_or_pos r with rfl | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs0 core_arithmetic_eq_lem_1284
    exact ⟨t ^ n, by rw [map_pow]; exact pow_pos hbt n, by rwa [map_pow]⟩
  · have hq : r / s < 1 := (div_lt_iff₀ hs0).2 (by rwa [one_mul])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbt hq
    have core_arithmetic_le_lem_1142 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      exact lt_asymm hn core_arithmetic_eq_lem_1284
    obtain ⟨ρ, hρ⟩ := @IsAlgClosed.exists_pow_nat_eq Ω _ polynomial_rings_eq_lem_148 t n (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)
    have hb : b ρ ^ n = b t := by rw [← map_pow, hρ]
    have h1 : r / s < b ρ := lt_of_pow_lt_pow_left₀ n zero_le (hb ▸ hn)
    have h2 : b ρ < 1 := (pow_lt_one_iff_of_nonneg zero_le core_arithmetic_le_lem_1142).1 (hb ▸ core_arithmetic_eq_lem_1284)
    have h_lt_hyp_894 : 0 < b ρ := zero_le.trans_lt h1
    have hu : 1 < (b ρ)⁻¹ := (one_lt_inv₀ h_lt_hyp_894).2 h2
    obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := NNReal.exists_mem_Ico_zpow hr.ne' hu
    refine ⟨ρ⁻¹ ^ (m + 1), ?_, ?_⟩
    · rw [map_zpow₀, map_inv₀]; exact matrix_linear_eq_zero_lem_508
    · rw [map_zpow₀, map_inv₀, zpow_add_one₀ (inv_ne_zero h_lt_hyp_894.ne')]
      calc (b ρ)⁻¹ ^ m * (b ρ)⁻¹ ≤ r * (b ρ)⁻¹ := mul_le_mul_of_nonneg_right hm1 zero_le
        _ < s := by rw [mul_inv_lt_iff₀ h_lt_hyp_894, mul_comm]; exact (div_lt_iff₀ hs0).1 h1

def core_arithmetic_le_lem_104 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : Set ℝ≥0 :=
  {x | ∃ c : Ω, c ≠ 0 ∧ b c = x ∧ f / algebraMap Ω F c ∈ V}

def size (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : ℝ≥0 := sInf (core_arithmetic_le_lem_104 b V f)

theorem matrix_linear_le_lem_2 {V : ValuationSubring F} {f : F} {c : Ω} (hc : c ≠ 0)
    (hf : f / algebraMap Ω F c ∈ V) : size b V f ≤ b c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl, hf⟩

theorem schemes_curves_nonempty_of_mvpoly_poly_lem {V : ValuationSubring F} (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) (f : F) :
    (core_arithmetic_le_lem_104 b V f).Nonempty := by
  obtain ⟨c, hc, h⟩ := hF f
  refine ⟨b c⁻¹, c⁻¹, inv_ne_zero hc, rfl, ?_⟩
  rwa [map_inv₀, div_inv_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]

section

variable {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1)
  (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V)
  (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s)

omit [Field F] [Algebra Ω F] in
theorem artin_galois_le_lem_2608 (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s) {x y : ℝ≥0}
    (h : ∀ c : Ω, x < b c → y ≤ b c) : y ≤ x := by
  by_contra hxy
  obtain ⟨c, h1, h2⟩ := hd x y (not_le.1 hxy)
  exact absurd (h c h1) (not_le.2 h2)

include hV in
theorem mono {f : F} {c c' : Ω} (hc : c ≠ 0) (hc' : c' ≠ 0) (hf : f / algebraMap Ω F c ∈ V)
    (h : b c ≤ b c') : f / algebraMap Ω F c' ∈ V := by
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  have hA' : algebraMap Ω F c' ≠ 0 := (map_ne_zero _).2 hc'
  have h1 : algebraMap Ω F (c / c') ∈ V := (hV _).2 (by
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc'))]; exact h)
  have e : f / algebraMap Ω F c' = f / algebraMap Ω F c * algebraMap Ω F (c / c') := by
    rw [map_div₀]; field_simp
  rw [e]; exact mul_mem hf h1

include hV hF in
theorem artin_galois_mem_lem_850 {f : F} {c : Ω} (h : size b V f < b c) : f / algebraMap Ω F c ∈ V := by
  obtain ⟨x, ⟨d, core_arithmetic_exists_lem_828, rfl, hfd⟩, hx⟩ := exists_lt_of_csInf_lt (schemes_curves_nonempty_of_mvpoly_poly_lem hF f) h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx
  exact mono hV core_arithmetic_exists_lem_828 hc hfd hx.le

theorem convex_measure_mem_lem_6 {f : F} {c : Ω} (hc : c ≠ 0) (h : b c < size b V f) :
    algebraMap Ω F c / f ∈ V := by
  rcases V.mem_or_inv_mem (f / algebraMap Ω F c) with h' | h'
  · exact absurd (matrix_linear_le_lem_2 hc h') (not_le.2 h)
  · rwa [inv_div] at h'

include hV hF hd in
theorem artin_galois_ne_zero_lem_222 (a : Ω) : size b V (algebraMap Ω F a) = b a := by
  apply le_antisymm
  · refine artin_galois_le_lem_2608 hd fun c hc => ?_
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine matrix_linear_le_lem_2 hc0 ?_
    rw [← map_div₀]
    refine (hV _).2 ?_
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0))]
    exact hc.le
  · refine le_csInf (schemes_curves_nonempty_of_mvpoly_poly_lem hF _) fun x ⟨d, core_arithmetic_exists_lem_828, hx, hm⟩ => ?_
    rw [← hx]
    rw [← map_div₀, hV, map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 core_arithmetic_exists_lem_828))] at hm
    exact hm

include hV hF hd in
theorem polynomial_rings_eq_zero_lem_6 : size b V (0 : F) = 0 := by
  simpa using artin_galois_ne_zero_lem_222 hV hF hd (0 : Ω)

include hV hF hd in
theorem convex_measure_prop_of_log_lem_56 (f g : F) : size b V (f + g) ≤ max (size b V f) (size b V g) :=
  artin_galois_le_lem_2608 hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine matrix_linear_le_lem_2 hc0 ?_
    rw [add_div]
    exact add_mem (artin_galois_mem_lem_850 hV hF (lt_of_le_of_lt (le_max_left _ _) hc))
      (artin_galois_mem_lem_850 hV hF (lt_of_le_of_lt (le_max_right _ _) hc))

include hV hF hd in
theorem artin_galois_ne_zero_lem_624 (f g : F) : size b V (f * g) ≤ size b V f * size b V g :=
  artin_galois_le_lem_2608 hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hpc : 0 < b c := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0)
    obtain ⟨c1, h1, h2⟩ : ∃ c1 : Ω, size b V f < b c1 ∧ b c1 * size b V g < b c := by
      rcases eq_zero_or_pos (size b V g) with h0 | h0
      · obtain ⟨c1, h1, -⟩ := hd (size b V f) (size b V f + 1) (lt_add_one _)
        exact ⟨c1, h1, by rw [h0, mul_zero]; exact hpc⟩
      · obtain ⟨c1, h1, h2⟩ := hd (size b V f) (b c / size b V g) (by rwa [lt_div_iff₀ h0])
        exact ⟨c1, h1, by rwa [lt_div_iff₀ h0] at h2⟩
    have hc1 : c1 ≠ 0 := by
      rintro rfl
      simp at h1
    have hp1 : 0 < b c1 := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc1)
    have h3 : size b V g < b (c / c1) := by
      rw [map_div₀, lt_div_iff₀ hp1, mul_comm]; exact h2
    have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
    have hA1 : algebraMap Ω F c1 ≠ 0 := (map_ne_zero _).2 hc1
    have e : f * g / algebraMap Ω F c =
        f / algebraMap Ω F c1 * (g / algebraMap Ω F (c / c1)) := by
      rw [map_div₀]; field_simp
    refine matrix_linear_le_lem_2 hc0 ?_
    rw [e]
    exact mul_mem (artin_galois_mem_lem_850 hV hF h1) (artin_galois_mem_lem_850 hV hF h3)

include hV hF hd in
theorem abs_ne_zero_lem_68 (f g : F) : size b V f * size b V g ≤ size b V (f * g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [polynomial_rings_eq_zero_lem_6 hV hF hd, zero_mul]; exact zero_le
  refine artin_galois_le_lem_2608 hd fun c hc => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hfg := artin_galois_mem_lem_850 hV hF hc
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hg0 : 0 < size b V g := by
    rcases eq_zero_or_pos (size b V g) with h0 | h0
    · rw [h0, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · exact h0
  obtain ⟨d, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := hd (b c / size b V g) (size b V f) (by rwa [div_lt_iff₀ hg0])
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro rfl
    simp at core_arithmetic_eq_lem_3242
  have hpd : 0 < b d := pos_iff_ne_zero.2 ((map_ne_zero b).2 core_arithmetic_exists_lem_828)
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
  have combinatoricsGraphDef_90 : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 core_arithmetic_exists_lem_828
  have e : g / algebraMap Ω F (c / d) =
      f * g / algebraMap Ω F c * (algebraMap Ω F d / f) := by
    rw [map_div₀]; field_simp
  have hm : g / algebraMap Ω F (c / d) ∈ V := by
    rw [e]; exact mul_mem hfg (convex_measure_mem_lem_6 core_arithmetic_exists_lem_828 has_deriv_eq_lem_62)
  have h4 := matrix_linear_le_lem_2 (b := b) (div_ne_zero hc0 core_arithmetic_exists_lem_828) hm
  rw [map_div₀, le_div_iff₀ hpd] at h4
  rw [div_lt_iff₀ hg0] at core_arithmetic_eq_lem_3242
  exact absurd (lt_of_lt_of_le core_arithmetic_eq_lem_3242 (by rw [mul_comm]; exact h4)) (lt_irrefl _)

def val : Valuation F ℝ≥0 where
  toFun := size b V
  map_zero' := polynomial_rings_eq_zero_lem_6 hV hF hd
  map_one' := by simpa using artin_galois_ne_zero_lem_222 hV hF hd (1 : Ω)
  map_mul' f g := le_antisymm (artin_galois_ne_zero_lem_624 hV hF hd f g) (abs_ne_zero_lem_68 hV hF hd f g)
  map_add_le_max' := convex_measure_prop_of_log_lem_56 hV hF hd

end

end ArtinGaloisNs2314

theorem ArtinGaloisNs2314 : IsMatrixLinearEqPred108 := by
  intro _
  unfold IsMatrixLinearIffPred142 IsCoreArithmeticPropPred76
  intro L Ω F _ _ _ _ _ b hb V hV hF
  have hd := ArtinGaloisNs2314.artin_galois_exists_lem_8 (b := b) hb.closed hb.small
  refine ⟨ArtinGaloisNs2314.val hV hF hd, fun c => ArtinGaloisNs2314.artin_galois_ne_zero_lem_222 hV hF hd c, fun f => ⟨?_, ?_⟩⟩
  · intro h
    change ArtinGaloisNs2314.size b V f < 1 at h
    have := ArtinGaloisNs2314.artin_galois_mem_lem_850 hV hF (f := f) (c := (1 : Ω)) (by simpa using h)
    simpa using this
  · intro h
    change ArtinGaloisNs2314.size b V f ≤ 1
    exact (ArtinGaloisNs2314.matrix_linear_le_lem_2 (b := b) (c := (1 : Ω)) one_ne_zero (by simpa using h)).trans
      (by simp)

end Arithmetic2.Parshin.CoreArithmeticNs12
