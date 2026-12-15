module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumFinrank
public import Proofs.ArtinGalois.CorollariesLocalArtinGaloisLe
public import Proofs.AbelianHeights.CorollariesNodeAbelianHeightsEqPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart74

@[expose] public section

namespace Corollaries
namespace AbelianHeightsLoopNs

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def finrankSubmoduleMatrixDef {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem abelian_heights_eq_of_prime_zmod_lem_16 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem det_eq_of_matrix_zmod_lem_12 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    finrankSubmoduleMatrixDef (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * finrankSubmoduleMatrixDef x y * M.det := by
  simp [finrankSubmoduleMatrixDef, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem convex_measure_prop_lem_20 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem abelian_heights_exists_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h_le_hyp_11598 : 20 ≤ p) :
    ∃ n s k, IsPrimeZmodDvdPred p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold IsPrimeZmodDvdPred
  have h_dvd_hyp_98 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_eq_hyp_9622 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_eq_hyp_9622 with h_eq_hyp_9622 | h_eq_hyp_9622
  · rcases h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (ArtinGaloisNs1126 : WeierstrassCurve K)

private theorem abelian_heights_le_lem_350 (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126) : abelianHeightsDef_714 v ArtinGaloisNs1126 0 = 1 := by
  have : √(v ArtinGaloisNs1126.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [abelianHeightsDef_714, this]

private theorem abelian_heights_le_lem_1164 (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126) (P : ArtinGaloisNs1126.toAffine.Point) :
    √(v ArtinGaloisNs1126.b₈) ≤ abelianHeightsDef_714 v ArtinGaloisNs1126 P ∧ abelianHeightsDef_714 v ArtinGaloisNs1126 P ≤ 1 ∧ 0 < abelianHeightsDef_714 v ArtinGaloisNs1126 P := by
  have h_dvd_hyp_98 : 0 < v ArtinGaloisNs1126.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v ArtinGaloisNs1126.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h_dvd_hyp_98).trans_le (le_max_right _ _)

variable (hL : AbelianHeightsStruct120) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126)
include hL core_arithmetic_eq_lem_15176 h

private theorem abelian_heights_eq_lem_2522 (P Q : ArtinGaloisNs1126.toAffine.Point) (hQ : abelianHeightsDef_714 v ArtinGaloisNs1126 Q = 1) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) = abelianHeightsDef_714 v ArtinGaloisNs1126 P := by
  obtain ⟨hs, hs1, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h P
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h P Q _ 1 rfl hQ.symm
  have h_dvd_hyp_98 : v ArtinGaloisNs1126.b₈ / (abelianHeightsDef_714 v ArtinGaloisNs1126 P * 1) ≤ abelianHeightsDef_714 v ArtinGaloisNs1126 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h_dvd_hyp_98, mul_one] at h_step_hyp_28838
  have hm : abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) ∈
      ({abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q), abelianHeightsDef_714 v ArtinGaloisNs1126 (P - Q)} : Multiset ℝ) := by simp
  rw [h_step_hyp_28838] at hm
  simpa using hm

private theorem abelian_heights_eq_lem_1612 (Q : ArtinGaloisNs1126.toAffine.Point) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (-Q) = abelianHeightsDef_714 v ArtinGaloisNs1126 Q := by
  obtain ⟨hs, hs1, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h Q
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h 0 Q 1 _ (abelian_heights_le_lem_350 v ArtinGaloisNs1126 h).symm rfl
  have h_dvd_hyp_98 : v ArtinGaloisNs1126.b₈ / (1 * abelianHeightsDef_714 v ArtinGaloisNs1126 Q) ≤ 1 * abelianHeightsDef_714 v ArtinGaloisNs1126 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h_dvd_hyp_98, one_mul] at h_step_hyp_28838
  have hm : abelianHeightsDef_714 v ArtinGaloisNs1126 (0 - Q) ∈
      ({abelianHeightsDef_714 v ArtinGaloisNs1126 (0 + Q), abelianHeightsDef_714 v ArtinGaloisNs1126 (0 - Q)} : Multiset ℝ) := by simp
  rw [h_step_hyp_28838] at hm
  simpa using hm

private theorem abelian_heights_eq_lem_452 (P Q : ArtinGaloisNs1126.toAffine.Point)
    (hPQ : abelianHeightsDef_714 v ArtinGaloisNs1126 P = abelianHeightsDef_714 v ArtinGaloisNs1126 Q) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) = 1 ∨ abelianHeightsDef_714 v ArtinGaloisNs1126 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h P
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at h_step_hyp_28838
  have hm : (1 : ℝ) ∈ ({1, max (abelianHeightsDef_714 v ArtinGaloisNs1126 P * abelianHeightsDef_714 v ArtinGaloisNs1126 P)
      (v ArtinGaloisNs1126.b₈ / (abelianHeightsDef_714 v ArtinGaloisNs1126 P * abelianHeightsDef_714 v ArtinGaloisNs1126 P))} : Multiset ℝ) := by simp
  rw [← h_step_hyp_28838] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem abelian_heights_eq_lem_368 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    (schemesCurvesDef_452 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : SchemesCurvesStruct92 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some]


private theorem zmod_eq_of_prime_lem_88 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, abelian_heights_eq_of_prime_zmod_lem_16, abelian_heights_eq_of_prime_zmod_lem_16, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem abelian_heights_eq_of_zmod_lem_48 {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    finrankSubmoduleMatrixDef (c • x) (c • y) = c * c * finrankSubmoduleMatrixDef x y := by
  simp [finrankSubmoduleMatrixDef]; ring

open ArtinGaloisLocalNs AbelianHeightsNodeNs AbelianHeightsNs128 in
theorem abelian_heights_eq_lem_2738 : AbelianHeightsLoopNs := by
  intro hL h_step_hyp_10878 h_step_hyp_44922 h_eq_hyp_8870 h_step_hyp_15340 h_step_hyp_36902 hMod F _ _ W p K hΔ hp h_le_hyp_12504 hK h_step_hyp_59630 h_mem_hyp_3948
  obtain ⟨w, hw, h_eq_hyp_1886⟩ := h_step_hyp_59630
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_lt_hyp_824 : 0 < valPrimeSpectrumDef_6 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold valPrimeSpectrumDef_6; omega
  have hj : valPrimeSpectrumDef_6 w (jInv W) < 0 := by
    have h1 : w.valuation F (jInv W) ≠ 0 := fun h => by rw [h] at h_eq_hyp_1886; exact absurd h_eq_hyp_1886 (by simp)
    have h2 := h_eq_hyp_1886
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold valPrimeSpectrumDef_6; omega
  have h_det_mem_hyp : 0 < finrank F K := Module.finrank_pos
  have h_eq_hyp_4166 : 0 < finrank ℚ F := Module.finrank_pos
  have he := finrank_le_of_prime_spectrum_prime_lem_6 w p hp
  by_contra hcon
  push Not at hcon
  have h_eventually_hyp_128 : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_31844, h_sum_eq_zero_hyp⟩ := artin_galois_ne_of_prime_spectrum_ideal_norm_lem w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_hyp_57466
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [h_step_hyp_57466]; exact_mod_cast this
  have hj0 : jInv W ≠ 0 := by
    intro h; rw [h] at hj; simp [valPrimeSpectrumDef_6] at hj
  have h_eq_zero_hyp_56 : v (algebraMap F _ (jInv W)) = N ^ (-valPrimeSpectrumDef_6 w (jInv W)) := h_step_hyp_31844 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-valPrimeSpectrumDef_6 w (p : F)) := by
    rw [← h_step_hyp_31844 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_lt_hyp_536 : 1 < v (algebraMap F _ (jInv W)) := by rw [h_eq_zero_hyp_56]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨CoreArithmeticNs2152, core_arithmetic_eq_lem_20322, r, h_le_hyp_10234, hu2, coreArithmeticDef_2740, h_mvpoly_poly_hyp_140, e, matrix_linear_eq_zero_lem_1192⟩ := abelian_heights_exists_lem_34 h_step_hyp_10878 v core_arithmetic_eq_lem_15176 W hΔ h_lt_hyp_536
  have hoff : ∃ T : SchemesCurvesStruct92 CoreArithmeticNs2152, p • T = 0 ∧
      abelianHeightsDef_714 v (CoreArithmeticNs2152.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h := abelian_heights_le_of_prime_lem_12 h_step_hyp_44922 v core_arithmetic_eq_lem_15176 CoreArithmeticNs2152 h_le_hyp_10234 coreArithmeticDef_2740 p (by omega) core_arithmetic_eq_lem_7230
    have h_val_hyp_224 : v (algebraMap F (AlgebraicClosure F) CoreArithmeticNs2152.Δ) = N ^ (valPrimeSpectrumDef_6 w (jInv W)) := by
      rw [eq_inv_of_mul_eq_one_left h_mvpoly_poly_hyp_140, h_eq_zero_hyp_56, _root_.zpow_neg, inv_inv]
    rw [hvp, h_val_hyp_224, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-valPrimeSpectrumDef_6 w (jInv W)) ≤ 12 * valPrimeSpectrumDef_6 w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-valPrimeSpectrumDef_6 w (jInv W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have core_arithmetic_eq_lem_23628 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_det_mem_hyp
    nlinarith
  obtain ⟨MatrixLinearNs2180, h_step_hyp_8242, val_fld_2864⟩ := hoff
  set ArtinGaloisNs1126 := CoreArithmeticNs2152.baseChange (AlgebraicClosure F) with h_step_hyp_59764
  have hx : ∀ X : SchemesCurvesStruct92 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ core_arithmetic_eq_lem_20322 := by
    intro X hX
    have h := matrix_linear_eq_zero_lem_1192 (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) core_arithmetic_eq_lem_20322 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (schemesCurvesDef_452 W σ P)) = abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_step_hyp_49362 : schemesCurvesDef_452 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some] at h
    have h_step_hyp_43982 : (e.symm (schemesCurvesDef_452 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_step_hyp_49362, hx _ hP, abelian_heights_eq_lem_368, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold abelianHeightsDef_714
    rw [h_step_hyp_43982, hσ]
  obtain ⟨n, s, k, h_step_hyp_8866⟩ := abelian_heights_exists_of_prime_lem_4 p hp h_le_hyp_12504
  obtain ⟨κ, hκ⟩ := h_step_hyp_15340 n h_step_hyp_8866.1
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, absDef_164, -⟩ := hMod _ _ hc
  obtain ⟨eg, linear_recurrence_eq_lem_96, ζ, hbg, -, hζ, hact⟩ := h_eq_hyp_8870 F W p n s k κ ρ ι τ μ hΔ (by omega) h_step_hyp_8866 hκ hρ absDef_164
  have h_step_hyp_40630 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [abelian_heights_eq_lem_2522 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740 _ _ hb, ha]
      zero_mem' := by simp [abelian_heights_le_lem_350 v ArtinGaloisNs1126 coreArithmeticDef_2740]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [abelian_heights_eq_lem_1612 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740, ha] }
  have h_mem_hyp_3954 : ∀ a, a ∈ S ↔ abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e MatrixLinearNs2180) (by rw [← map_nsmul, h_step_hyp_8242, map_zero])
  have h_step_hyp_46202 : a₀ ∉ S := by
    rw [h_mem_hyp_3954, ha₀, e.symm_apply_apply]
    exact val_fld_2864
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ h_eq_hyp_7896 hσ
    obtain ⟨t, g, h_step_hyp_28446, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := convex_measure_prop_lem_20 eg hbg.1 hbg.2 eg (schemesCurvesDef_452 W σ)
    have h_step_hyp_45128 : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (h_mem_hyp_3948 σ h_eq_hyp_7896 (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := zmod_eq_of_prime_lem_88 f h_step_hyp_45128
    have matrix_linear_eq_lem_7668 : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (eg (f a₀))) =
          abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases abelian_heights_eq_lem_452 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740 _ _ heq with h1 | h1
      · right
        rw [h_mem_hyp_3954, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [h_mem_hyp_3954, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases matrix_linear_eq_lem_7668 with h | h
      · left
        by_contra h1
        apply h_step_hyp_46202
        have := polynomial_rings_eq_of_mvpoly_poly_lem_560 (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply h_step_hyp_46202
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := polynomial_rings_eq_of_mvpoly_poly_lem_560 (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := det_eq_of_matrix_zmod_lem_12 t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, abelian_heights_eq_of_zmod_lem_48, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [finrankSubmoduleMatrixDef] using h1
    have core_arithmetic_eq_lem_1284 : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [h_step_hyp_28446, core_arithmetic_eq_lem_1284, ZMod.val_one, pow_one]
  have h1 := h_sum_eq_zero_hyp K hK ζ h_step_hyp_40630 hζ1 hfix
  have core_arithmetic_eq_lem_23628 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast h_det_mem_hyp
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast h_eq_hyp_4166
  nlinarith

end AbelianHeightsLoopNs
end Corollaries
