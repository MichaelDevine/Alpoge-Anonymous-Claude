import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.AbelianHeights.AbelianHeightsNs60AbelianHeightsEq
import Proofs.ArtinGalois.ArtinGaloisNs3124ConvexMeasureLe
import Proofs.CoreArithmetic.GCoreArithmeticEqPart4
import Proofs.MatrixLinear.AbelianHeightsNs202MatrixLinearMem
import Proofs.ArtinGalois.AbelianHeightsNs202ArtinGaloisEq
import Proofs.AbelianHeights.AbelianHeightsNs202AbsEq892

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs202

noncomputable section

theorem abelian_heights_le_lem_584 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (AbelianHeightsNs446.MatrixLinearNs650 A B m : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B n : ℝ) := by
  unfold AbelianHeightsNs446.MatrixLinearNs650
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem abelian_heights_eq_lem_1656 : PolynomialRingsNs360.G.ArtinGaloisNs2546 := by
  intro A B hA hU F hF x y N hx hy h_not_hyp_142 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_hyp_4490 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, hlj, F', h_finrank_le_hyp_92, h_step_hyp_30294, h_step_hyp_15830, h_step_hyp_29088⟩ := PolynomialRingsNs360.G.artin_galois_eq_lem_3212 F hF (discrDef_12 τ) hx
  obtain ⟨L, -, hc⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ) = discrDef_12 τ := by
    rw [PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_2096, div_one, PolynomialRingsNs360.norm_iff_lem_6]
  have h_lt_hyp_4 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = discrDef_12 τ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_le_hyp_1048⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.2 _ L (hj0.trans h_lt_hyp_4.symm)
  have polynomial_rings_mem_lem_364 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ).lattice : Set ℂ) := by
      rw [h_le_hyp_1048]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_le_hyp_4490
  have h_deg_tot_deg_le_hyp : (N : ℂ) * (s / N) ∈ L.lattice := (polynomial_rings_mem_lem_364 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have artin_galois_exists_of_submodule_matrix_lem : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_le_hyp_5788
    obtain ⟨m, n, e⟩ := (polynomial_rings_mem_lem_364 _).1 h_le_hyp_5788
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have matrix_linear_eq_lem_9940 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := PolynomialRingsNs360.J.AbelianHeightsNs220.matrix_linear_eq_zero_lem_1058 τ matrix_linear_eq_lem_9940
    have hk' : (k : ℤ) = N * m := by linarith
    have h_step_hyp_62912 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_step_hyp_56120 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L (s / N) N hN h_deg_tot_deg_le_hyp
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_eq_hyp_9128 : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (polynomial_rings_mem_lem_364 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (polynomial_rings_mem_lem_364 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_step_hyp_18670 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' = discrDef_12 τ' := by
    rw [← PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_1626 _ _ h_eq_hyp_9128, PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_2096, hq, PolynomialRingsNs360.norm_iff_lem_6]
  have h_step_hyp_29246 : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra coeff_ne_zero_of_val_lem
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact coeff_ne_zero_of_val_lem ⟨n, rfl⟩
    exact h_not_hyp_142 (h_lt_hyp_4 ▸ (PolynomialRingsNs360.J.matrix_linear_eq_lem_5040 _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := PolynomialRingsNs360.G.AbelianHeightsNs202.matrix_linear_eq_lem_11074 PolynomialRingsNs360.G.matrix_linear_eq_lem_2762 F' l h_step_hyp_30294 L hc h_step_hyp_29246 (s / N) N hN h_deg_tot_deg_le_hyp L' hL'
    (by rw [h_step_hyp_18670]; exact h_finrank_le_hyp_92 hy)
  have hao : addOrderOf (artinGaloisDef_824 L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(PolynomialRingsNs360.G.AbelianHeightsNs60.matrix_linear_eq_lem_5508 l L hc _ N).1 h_deg_tot_deg_le_hyp,
      fun m hm hm0 h => ?_⟩
    exact absurd (artin_galois_exists_of_submodule_matrix_lem m hm0 ((PolynomialRingsNs360.G.AbelianHeightsNs60.matrix_linear_eq_lem_5508 l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, h_step_hyp_30294⟩
  have hst : AbelianHeightsNs446.IsAbelianHeightsExistsPred120 (AbelianHeightsNs446.CoreArithmeticNs2748 lF) N :=
    PolynomialRingsNs360.G.artin_galois_eq_lem_416 F' h_step_hyp_15830 lF h_ne_zero_hyp_608 val_fld_1682 (artinGaloisDef_824 L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have h_step_hyp_34420 : (AbelianHeightsNs446.CoreArithmeticNs2748 (lF : ℂ)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (lF : ℂ)).Δ = discrDef_12 τ := hlj
  have hno : IsArtinGaloisExistsPred338 (AbelianHeightsNs446.CoreArithmeticNs2748 lF) := PolynomialRingsNs360.G.core_arithmetic_eq_lem_25512 F' h_step_hyp_15830 lF (by rw [h_step_hyp_34420]; exact h_not_hyp_142)
  have : NumberField F' := {}
  have hΔ : (AbelianHeightsNs446.CoreArithmeticNs2748 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, PolynomialRingsNs360.G.AbelianHeightsNs202.artin_galois_eq_lem_554, (artin_galois_eq_lem_4986 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_608)) (pow_ne_zero _ this) e
  have : (AbelianHeightsNs446.CoreArithmeticNs2748 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := PolynomialRingsNs360.G.abelian_heights_eq_lem_2512 A B hA hU F' (AbelianHeightsNs446.CoreArithmeticNs2748 lF) N hno hst
  refine htop.trans ?_
  unfold PolynomialRingsNs1846
  have hk := abelian_heights_le_lem_584 (by linarith : (0 : ℝ) ≤ A) B h_step_hyp_29088
  have h0 : (0 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_5036 : (0 : ℝ) ≤ AbelianHeightsNs446.abelianHeightsDef_546 := by unfold AbelianHeightsNs446.abelianHeightsDef_546; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)
  have h2 : 2 * AbelianHeightsNs446.abelianHeightsDef_546 * (AbelianHeightsNs446.MatrixLinearNs650 A B (Module.finrank ℚ F') : ℝ) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) ≤
      2 * AbelianHeightsNs446.abelianHeightsDef_546 * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ F) : ℝ) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * AbelianHeightsNs446.abelianHeightsDef_546)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end PolynomialRingsNs360.G.AbelianHeightsNs202

namespace PolynomialRingsNs360.G

theorem abelian_heights_eq_lem_2758 : ArtinGaloisNs2546 := AbelianHeightsNs202.abelian_heights_eq_lem_1656

end PolynomialRingsNs360.G
