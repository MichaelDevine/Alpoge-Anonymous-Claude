import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs60CoeffEq124
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe
import Proofs.MatrixLinear.ArtinGaloisMainNs2MatrixLinear1186
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52
import Proofs.MatrixLinear.AbelianHeightsNs468MatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs60

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem abelian_heights_eq_lem_1934 (l : ℂ) : (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    ring
  have hD : (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem deg_ne_zero_lem_2 (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ = x := by
  have IsPolyCoeffNatDegLePred6 : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [IsPolyCoeffNatDegLePred6]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have h_ne_zero_hyp_608 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have val_fld_1682 : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, h_ne_zero_hyp_608, val_fld_1682, ?_⟩
  rw [abelian_heights_eq_lem_1934, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_608)
    (pow_ne_zero _ (sub_ne_zero.mpr val_fld_1682))), mul_one]

theorem abelian_heights_eq_lem_644 (σ : ℂ →+* ℂ) (l : ℂ) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 (σ l)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (σ l)).Δ = σ ((AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ) := by
  rw [abelian_heights_eq_lem_1934, abelian_heights_eq_lem_1934]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem abelian_heights_eq_lem_2824 (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L'' = σ (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L') := by
  unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem abelian_heights_eq_lem_1626 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' := by
  obtain ⟨a, b⟩ := PolynomialRingsNs360.J.AbelianHeightsNs220.tensor_liouville_eq_lem_158 L L' h
  unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
  rw [a, b]

theorem abelian_heights_eq_lem_2096 (a b : ℂ) (h : 0 < (b / a).im) :
    PolynomialRingsNs360.P.combinatoricsGraphDef_230 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 a b h) = artinGaloisDef_834 (b / a) :=
  PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.1 _ h

theorem matrix_linear_eq_lem_5508 (l : ℂ) (L : PeriodPair) (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • artinGaloisDef_824 L l z = 0 := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L hc
  have e : artinGaloisDef_824 L l ((k : ℂ) * z) = k • artinGaloisDef_824 L l z := by
    have := map_nsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L matrix_linear_le_lem_250) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (det_exists_lem_30 _).symm

theorem artin_galois_ne_zero_lem_426 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem abelian_heights_prop_lem_398 (l : ℂ) (CoreArithmeticNs428 L'' : PeriodPair) (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 CoreArithmeticNs428 (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l)
    (h_step_hyp_26672 : AbelianHeightsNs446.MatrixLinearNs1640.CombinatoricsGraphNs10 CoreArithmeticNs428) (w : ℂ) (hA : IsArtinGaloisIffPred74 CoreArithmeticNs428 L'' w) (N : ℕ) (hN : 0 < N)
    (h_deg_tot_deg_le_hyp : (N : ℂ) * w ∈ CoreArithmeticNs428.lattice) (artin_galois_exists_of_submodule_matrix_lem : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ CoreArithmeticNs428.lattice → N ≤ k) :
    IsPolynomialRingsExistsPred266 N (PolynomialRingsNs360.P.combinatoricsGraphDef_230 CoreArithmeticNs428) (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L'') := by
  obtain ⟨P, hP, h_eq_hyp_2798⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_3990 L''
  have hsub : CoreArithmeticNs428.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : CoreArithmeticNs428.ω₁ ∈ CoreArithmeticNs428.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : CoreArithmeticNs428.ω₂ ∈ CoreArithmeticNs428.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with h_step_hyp_22732
  have h0 : CoreArithmeticNs428.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : CoreArithmeticNs428.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have h_step_hyp_30152 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_326 l CoreArithmeticNs428 P M hc h0 h1
  have h_step_hyp_6472 : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624 CoreArithmeticNs428 P (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) = AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624 CoreArithmeticNs428 L'' (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) := by
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624, hP]
  rw [h_step_hyp_6472, abelian_heights_eq_lem_1262 l CoreArithmeticNs428 L'' hc w hA, AbelianHeightsNs446.nat_deg_exists_lem, Nat.card_zmultiples] at h_step_hyp_30152
  have hao : addOrderOf (artinGaloisDef_824 CoreArithmeticNs428 l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(matrix_linear_eq_lem_5508 l CoreArithmeticNs428 hc w N).1 h_deg_tot_deg_le_hyp, fun m hm hm0 h => ?_⟩
    exact absurd (artin_galois_exists_of_submodule_matrix_lem m hm0 ((matrix_linear_eq_lem_5508 l CoreArithmeticNs428 hc w m).2 h)) (not_le.2 hm)
  rw [hao] at h_step_hyp_30152
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_12292 CoreArithmeticNs428 P M h0 h1 ⟨w, hwP, fun k hk h_le_hyp_5788 => h_step_hyp_30152 ▸ artin_galois_exists_of_submodule_matrix_lem k hk h_le_hyp_5788⟩
  have hP1 := artin_galois_ne_zero_lem_426 P h_eq_hyp_2798.1
  have val_fld_5668 := artin_galois_ne_zero_lem_426 CoreArithmeticNs428 h_step_hyp_26672.1
  set z := CoreArithmeticNs428.ω₂ / CoreArithmeticNs428.ω₁ with h_step_hyp_5108
  set z' := P.ω₂ / P.ω₁ with h_step_hyp_39472
  have hz : z * CoreArithmeticNs428.ω₁ = CoreArithmeticNs428.ω₂ := div_mul_cancel₀ _ val_fld_5668
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re key
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have h_det_prod_eq_hyp : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * core_arithmetic_eq_of_has_deriv_lem + ((n0 : ℝ) * z'.im) * core_arithmetic_eq_of_has_deriv_lem_2
  have hpos : 0 < M.det := by
    have coeff_ne_zero_of_val_lem : M.det ≠ 0 := by
      intro h
      rw [h] at h_step_hyp_30152
      simp at h_step_hyp_30152
      omega
    have core_arithmetic_eq_lem_15176 : 0 < z'.im := h_eq_hyp_2798.1
    have hb : 0 < z.im := h_step_hyp_26672.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt core_arithmetic_eq_lem_15176
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [h_det_prod_eq_hyp] at coeff_ne_zero_of_val_lem ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with h_step_hyp_50890
  have h_det_hyp_78 : g.det = M.det := by
    rw [h_det_prod_eq_hyp]
    simp [g, Matrix.det_fin_two_of]
    ring
  have h_lt_hyp_276 : IsDetMatrixLtPred g z' z := by
    refine ⟨h_det_hyp_78 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := PolynomialRingsNs360.J.matrix_linear_eq_lem_7974 g z' z h_eq_hyp_2798.1 h_lt_hyp_276
  have hcont : PolynomialRingsNs360.J.cont_eq_lem g = 1 := by
    apply hprim
    have dA : ((PolynomialRingsNs360.J.cont_eq_lem g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have h_le_hyp_2858 : ((PolynomialRingsNs360.J.cont_eq_lem g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have h_eq_hyp_6936 := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have h_eq_hyp_9234 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have h_step_hyp_32394 := h_le_hyp_2858.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have h_eq_hyp_9562 := h_le_hyp_2858.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact h_eq_hyp_9562
    · exact h_step_hyp_32394
    · exact h_eq_hyp_9234
    · exact h_eq_hyp_6936
  have hN' : (g.det / ((PolynomialRingsNs360.J.cont_eq_lem g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, h_det_hyp_78]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.1 CoreArithmeticNs428 h_step_hyp_26672.1, ← abelian_heights_eq_lem_1626 P L'' hP, PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.1 P h_eq_hyp_2798.1]
  exact PolynomialRingsNs360.J.matrix_linear_eq_lem_10672 _ _ _ hR

theorem abelian_heights_lt_lem_42 (hTR : PolynomialRingsNs360.G.IsArtinGaloisLtPred92) : PolynomialRingsNs360.G.MvpolyPolyCardStruct66 := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_hyp_4490 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, hlj⟩ := deg_ne_zero_lem_2 (discrDef_12 τ)
  obtain ⟨L, -, hc⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ) = discrDef_12 τ := by
    rw [abelian_heights_eq_lem_2096, div_one, PolynomialRingsNs360.norm_iff_lem_6]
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
    rw [← abelian_heights_eq_lem_1626 _ _ h_eq_hyp_9128, abelian_heights_eq_lem_2096, hq, PolynomialRingsNs360.norm_iff_lem_6]
  have h_le_hyp_11494 : σ l ≠ 0 := (map_ne_zero σ).mpr h_ne_zero_hyp_608
  have hσ1 : σ l ≠ 1 := fun h => val_fld_1682 (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨CoreArithmeticNs428, h_step_hyp_17198, hcs⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 (σ l) h_le_hyp_11494 hσ1
  obtain ⟨-, -, hsurj⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 (σ l) CoreArithmeticNs428 hcs
  obtain ⟨w'', hw''⟩ := hsurj (artinGaloisDef_778 σ l (artinGaloisDef_824 L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ CoreArithmeticNs428.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [matrix_linear_eq_lem_5508 (σ l) CoreArithmeticNs428 hcs, matrix_linear_eq_lem_5508 l L hc]
    change k • AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 CoreArithmeticNs428 (AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l)) (AbelianHeightsNs446.CoreArithmeticNs2748 (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (inj_exists_lem_20 σ l)]
  obtain ⟨L'', h_step_hyp_24320⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 CoreArithmeticNs428 w'' N hN ((key N).2 h_deg_tot_deg_le_hyp)
  obtain ⟨h2, h3⟩ := hTR σ l L CoreArithmeticNs428 hc hcs (s / N) N hN h_deg_tot_deg_le_hyp L' hL' w'' hw'' L'' h_step_hyp_24320
  have hR := abelian_heights_prop_lem_398 (σ l) CoreArithmeticNs428 L'' hcs h_step_hyp_17198 w'' h_step_hyp_24320 N hN ((key N).2 h_deg_tot_deg_le_hyp)
    (fun k hk h_le_hyp_5788 => artin_galois_exists_of_submodule_matrix_lem k hk ((key k).1 h_le_hyp_5788))
  rwa [abelian_heights_eq_lem_2824 σ L' L'' h2 h3, h_step_hyp_18670, PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.1 CoreArithmeticNs428 (σ l) hcs, abelian_heights_eq_lem_644, hlj] at hR

end

end PolynomialRingsNs360.G.AbelianHeightsNs60

namespace PolynomialRingsNs360.G

theorem card_eq_lem_362 : MvpolyPolyCardStruct66 := AbelianHeightsNs60.abelian_heights_lt_lem_42 matrix_linear_eq_lem_2762

end PolynomialRingsNs360.G
